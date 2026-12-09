import Lean
import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-!
# `kit_closure`: the closure tactic of the cast kit

A goal `IsCastIso e` (or `IsCast θ`) is split along the structure of `e`: `≪≫` (`IsCastIso.trans`), `.symm`, `whiskerLeftIso`,
`whiskerRightIso`, `≪⊗≫` and the coherence isos `⊗𝟙` (unfolded to their associators and unitors), `Iso.refl`, `eqToIso`, the
structural isos `α_ λ_ ρ_` (casts under `Bicategory.Strict`), `(tensorFun B).map₂Iso (Iso.prod e e')` (`IsCastIso.tensor_map₂_prod`); at
the hom level `≫`, `◁`, `▷`, `𝟙`, `eqToHom`, `.hom`, `.inv`. A leaf `IsCastIso (c args)` for a named cell `c` is closed by the lemma
`isCast_c` (or `isCast_c_of`, whose hypotheses are closed recursively) resolved by name in the current scope — so G1's per-field
corollaries, G2's unit/hex-variant casts and the kit's own cells are all reached by the one convention `isCast_<cell>`. When no rule
applies, the cell is unfolded one step (one delta step, else `whnfR`, else `whnf` at `instances` transparency for a coherence
instance's projection) and the tactic tries again; a leaf with no lemma is reported by name.
The dispatch is by the head constant, never by unification against every lemma, so the tactic is fast on the deep terms of the bricks.
-/

open Lean Elab Tactic Meta

namespace Cattrace.CastClosure

/-- Resolve a short lemma name in the current scope (namespaces and `open`s of the calling module). -/
def resolveLemma? (s : String) : TacticM (Option Name) := do
  try
    let n ← realizeGlobalConstNoOverload (mkIdent s.toName)
    return some n
  catch _ => return none

/-- A side goal that is not a cast goal (e.g. the one-hole hypothesis `s.holes ≤ 1` of `Word.transport_isCast`): `decide`, else `simp`. -/
def dischargeSide (g : MVarId) : TacticM Bool := do
  let saved ← saveState; let goals ← getGoals
  try
    setGoals [g]
    let holes := mkIdent `Cattrace.BraidedMonoidalBicategory.Obj.holes   -- an explicit name: not subject to hygiene
    evalTactic (← `(tactic| first | decide | simp [$holes:ident]))
    let ok := (← getUnsolvedGoals).isEmpty
    if ok then setGoals goals; return true
    restoreState saved; return false
  catch _ => restoreState saved; return false

/-- The last component of the head constant of a 1-cell (`"id"`, `"eqToHom"`, `"braid"`, `"assoc"`, `"assocInv"`, `"eval"` for `Word.eval`,
`"tensorHom"`, …), to pick the specialization of a two-argument cell by the SHAPE of its arguments instead of trying every lemma (each
failing unification against a deep composite costs thousands of heartbeats). -/
def shapeOf (x : Expr) : String :=
  match x.getAppFn with
  | .const n _ =>
    let s := n.components.getLast!.toString
    if s == "tensorHom" && x.getAppNumArgs ≥ 2 then
      let a := x.getAppArgs[x.getAppNumArgs - 2]!; let b := x.getAppArgs[x.getAppNumArgs - 1]!
      if a.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.id && b.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.id then "idTensor" else "tensorHom"
    else s
  | _ => ""

/-- The two components of a 1-cell pair `f ×ₘ g` of `B × B` (`Prod.mk`), if the expression is one. -/
def pairOf? (x : Expr) : Option (Expr × Expr) :=
  match x.getAppFn with
  | .const n _ => if (n.components.getLast!.toString == "mkHom" || n.components.getLast!.toString == "mk") && x.getAppNumArgs ≥ 2 then   -- `×ₘ` is `Prod.mkHom`
      some (x.getAppArgs[x.getAppNumArgs - 2]!, x.getAppArgs[x.getAppNumArgs - 1]!) else none
  | _ => none

/-- The cast lemmas for a tensorator `(tensorFun B).mapComp (a ×ₘ b) (c ×ₘ d)` matching the SHAPES of the four components (Schommer-Pries's
cubical conditions, QS.3 at a braiding, a cast 1-cell; G2's `isCast_mapComp_id_left/right`): never a blind attempt against a Σ-shaped pair. -/
def mapCompAlternatives (args : Array Expr) : List String :=
  let k := args.size
  if k < 2 then [] else
  match pairOf? args[k-2]!, pairOf? args[k-1]! with
  | some (a, b), some (c, d) =>
    let (sa, sb, sc, sd) := (shapeOf a, shapeOf b, shapeOf c, shapeOf d)
    (if sc == "id" then ["isCast_tensor_mapComp_cubical_fst"] else []) ++ (if sb == "id" then ["isCast_tensor_mapComp_cubical_snd"] else []) ++
    (if sc == "braid" then ["isCast_tensor_mapComp_braid_fst"] else []) ++ (if sb == "braid" then ["isCast_tensor_mapComp_braid_snd"] else []) ++
    (if sa == "id" && sb == "eqToHom" && sd == "id" then ["isCast_tensor_mapComp_id_eqToHom_fst"] else []) ++
    (if sa == "eqToHom" && sb == "id" && sc == "id" then ["isCast_tensor_mapComp_eqToHom_id_snd"] else []) ++
    (if sa == "id" && sc == "id" then ["isCast_mapComp_id_left"] else []) ++ (if sb == "id" && sd == "id" then ["isCast_mapComp_id_right"] else [])
  | _, _ => ["isCast_tensor_mapComp_cubical_fst", "isCast_tensor_mapComp_cubical_snd"]

/-- Alternative lemma names for a head constant whose cast lemmas are specializations (QS.2, QS.3, GM3 shapes); for `braidNat f g`,
`blockInterchange f g` and the tensorator only the lemmas matching the shapes of the arguments. -/
def alternatives (s : String) (args : Array Expr) : List String :=
  let k := args.size
  let (sf, sg) := if k ≥ 2 then (shapeOf args[k-2]!, shapeOf args[k-1]!) else ("", "")
  ["isCast_" ++ s, "isCast_" ++ s ++ "_of", "xqs_isCast_" ++ s] ++   -- G3's QuasistrictCastsG3 states some cells under `xqs_isCast_<cell>`
  (if s == "braidNat" then
      (if sf == "id" && sg == "id" then ["isCast_braidNat_id_id"] else []) ++
      (if sf == "id" then ["isCast_braidNat_id_fst"] else []) ++ (if sg == "id" then ["isCast_braidNat_id_snd"] else []) ++
      (if sf == "eqToHom" then ["isCast_braidNat_eqToHom_fst"] else []) ++ (if sg == "eqToHom" then ["isCast_braidNat_eqToHom_snd"] else []) ++
      (if sf == "braid" then ["isCast_braidNat_braid_fst"] else []) ++ (if sg == "braid" then ["isCast_braidNat_braid_snd"] else []) ++
      (if sf == "idTensor" then ["isCast_braidNat_idTensor_fst"] else []) ++ (if sg == "idTensor" then ["isCast_braidNat_idTensor_snd"] else [])
   else if s == "blockInterchange" then
      (if sf == "id" then ["isCast_blockInterchange_id_fst"] else []) ++ (if sg == "id" then ["isCast_blockInterchange_id_snd"] else []) ++
      (if sf == "braid" then ["isCast_blockInterchange_braid_fst"] else []) ++ (if sg == "braid" then ["isCast_blockInterchange_braid_snd"] else []) ++
      (if sf == "eqToHom" then ["isCast_blockInterchange_eqToHom_fst"] else []) ++ (if sg == "eqToHom" then ["isCast_blockInterchange_eqToHom_snd"] else []) ++
      (if sf == "eval" then ["isCast_blockInterchange_eval"] else []) ++ (if sg == "eval" then ["isCast_blockInterchange_eval_snd"] else []) ++   -- G3's XiRebrConjCastIc / G3's Ic2 (landed): a braid WORD in a slot, by induction on the word
      (if sg == "eval" then ["isCast_blockInterchange_braidWord_right"] else []) ++ (if sf == "eval" then ["isCast_blockInterchange_braidWord_left"] else []) ++
      (if sg == "assoc" then ["isCast_blockInterchange_assoc_snd"] else []) ++ (if sf == "assoc" then ["isCast_blockInterchange_assoc_fst"] else []) ++
      (if sg == "assocInv" then ["isCast_blockInterchange_assocInv_snd"] else []) ++ (if sf == "assocInv" then ["isCast_blockInterchange_assocInv_fst"] else [])
   else if s == "mapComp" then mapCompAlternatives args   -- the tensorator (GM3 cubical, QS.3, at a cast pair), by the shapes of the four components
   else if s == "lunitUnitIso'" then ["isCast_lunitEquiv_unit"]
   else if s == "rebr" then ["rebr_isCast"]                      -- G4's EvalIsCast (landset_rebr)
   else if s == "transport" then ["Word.transport_isCast"]       -- G2's TransportCast (one hole; the side goal by `dischargeSide`)
   else if s == "unitBlockMerge" then ["isCast_unitBlockMerge_id_left"]
   else if s == "blockUnitMerge" then ["isCast_blockUnitMerge_id_right"]
   else if s == "slotPast" then ["isCast_slotPast_id", "isCast_slotPast_braid"]
   else if s == "slotTopInsert" then ["isCast_slotTopInsert_id", "isCast_slotTopInsert_braid"]
   else if s == "slotTopSinkPast" then ["isCast_slotTopSinkPast_id", "isCast_slotTopSinkPast_braid"]
   else if s == "srcBottomPast" then ["isCast_srcBottomPast_id", "isCast_srcBottomPast_braid"]
   else if s == "sinkBottomPast" then ["isCast_sinkBottomPast_braid"]
   else if s == "unitApp" then ["isCast_lunitEquiv_unit", "isCast_runitEquiv_unit", "isCast_assocUnit"]
   else if s == "counitApp" then ["isCast_lunitEquiv_counit", "isCast_runitEquiv_counit", "isCast_assocCounit"]
   else if s == "interchanger" then ["isCast_interchanger_id_fst", "isCast_interchanger_id_snd", "isCast_interchanger_braid_fst", "isCast_interchanger_braid_snd"]
   else [])

/-- One unfolding step of the head of `e`: a reducible head by `whnfR`, else the definition unfolded once. -/
def unfoldStep (e : Expr) : MetaM (Option Expr) := do
  -- one delta step first (an `abbrev` chain is walked one name at a time, so a lemma on an intermediate name is found)
  if let some e₁ ← unfoldDefinition? e then return some e₁
  let e' ← whnfR e
  if e' != e then return some e'
  -- a projection of a coherence instance (`(BicategoricalCoherence.assoc f g h).iso`): the instance unfolds at `instances` transparency
  let e'' ← withTransparency .instances (whnf e)
  if e'' != e then return some e''
  return none

/-- `apply` the constant `n` to the goal and return the new goals. -/
def applyConst (g : MVarId) (n : Name) : TacticM (List MVarId) := do
  let e ← mkConstWithFreshMVarLevels n
  g.apply e

/-- The head constant of an expression, as the last component of its name. -/
def headShort (e : Expr) : Option String :=
  match e.getAppFn with
  | .const n _ => some (n.components.getLast!.toString)
  | _ => none

/-- A tactic attempt with its own heartbeat budget (a fifth of the default), every exception (including a timeout) caught and the
state restored: a candidate lemma whose unification would have to unfold a deep cell fails fast instead of killing the proof. -/
def withBudget {α : Type} (x : TacticM α) : TacticM α :=
  controlAt CoreM fun runInBase =>
    withReader (fun (ctx : Core.Context) => { ctx with maxHeartbeats := 15000 * 1000 }) (runInBase x)

def attempt (label : String) (x : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  let verbose := (← IO.getEnv "KIT_VERBOSE").isSome
  let h₀ ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (do withBudget (withCurrHeartbeats x)
        if verbose then logInfo m!"kit_closure: attempt {label} ok, {((← IO.getNumHeartbeats) - h₀) / 1000} hb"
        return true)
    (fun ex => do
      restoreState saved
      if verbose then logInfo m!"kit_closure: attempt {label} failed, {((← IO.getNumHeartbeats) - h₀) / 1000} hb: {ex.toMessageData}"
      return false)

/-! ### Reifying a coherence 1-cell as a `Word`

`blockInterchange f g` with `g` a composite of braidings, associators, identities and their whiskerings (the engine's smart_swap with a
crossing partner) is closed by `isCast_blockInterchange_of_eval_snd f w rfl` once `g` is read back as a `Word w` with `w.eval ≡ g`. -/

partial def reifyObj (X : Expr) : MetaM Expr := do
  let X ← instantiateMVars X
  if X.getAppFn.isConstOf `Cattrace.MonoidalBicategory.tensorObj && X.getAppNumArgs ≥ 2 then
    let a := X.getAppArgs[X.getAppNumArgs - 2]!; let b := X.getAppArgs[X.getAppNumArgs - 1]!
    mkAppM `Cattrace.BraidedMonoidalBicategory.Obj.tensor #[← reifyObj a, ← reifyObj b]
  else mkAppM `Cattrace.BraidedMonoidalBicategory.Obj.atom #[X]

partial def reifyWord (g : Expr) : MetaM Expr := do
  let g ← instantiateMVars g
  let args := g.getAppArgs; let k := args.size
  match g.getAppFn with
  | .const n _ =>
    if n == `Cattrace.BraidedMonoidalBicategory.Word.eval && k ≥ 1 then
      return args[k-1]!                                   -- a literal `Word.eval w` (G3's leaves `blockInterchange u.eval v.eval`): the word itself
    else if n == `Cattrace.MonoidalBicategory.assoc && k ≥ 3 then
      mkAppM `Cattrace.BraidedMonoidalBicategory.Word.assoc #[← reifyObj args[k-3]!, ← reifyObj args[k-2]!, ← reifyObj args[k-1]!]
    else if n == `Cattrace.MonoidalBicategory.assocInv && k ≥ 3 then
      mkAppM `Cattrace.BraidedMonoidalBicategory.Word.assocInv #[← reifyObj args[k-3]!, ← reifyObj args[k-2]!, ← reifyObj args[k-1]!]
    else if n == `Cattrace.BraidedMonoidalBicategory.braid && k ≥ 2 then
      mkAppM `Cattrace.BraidedMonoidalBicategory.Word.braid #[← reifyObj args[k-2]!, ← reifyObj args[k-1]!]
    else if n == ``CategoryTheory.CategoryStruct.id && k ≥ 1 then
      mkAppM `Cattrace.BraidedMonoidalBicategory.Word.id #[← reifyObj args[k-1]!]
    else if n == ``CategoryTheory.CategoryStruct.comp && k ≥ 2 then
      mkAppM `Cattrace.BraidedMonoidalBicategory.Word.comp #[← reifyWord args[k-2]!, ← reifyWord args[k-1]!]
    else if n == `Cattrace.MonoidalBicategory.tensorHom && k ≥ 2 then
      let f := args[k-2]!; let h := args[k-1]!
      if f.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.id && f.getAppNumArgs ≥ 1 then
        mkAppM `Cattrace.BraidedMonoidalBicategory.Word.whiskerL #[← reifyObj f.getAppArgs.back!, ← reifyWord h]
      else if h.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.id && h.getAppNumArgs ≥ 1 then
        mkAppM `Cattrace.BraidedMonoidalBicategory.Word.whiskerR #[← reifyWord f, ← reifyObj h.getAppArgs.back!]
      else throwError "reifyWord: a tensor of two non-identities"
    else throwError "reifyWord: {n}"
  | _ => throwError "reifyWord: not an application"

/-- `IsCastIso (blockInterchange f g)` with `g` (else `f`) a coherence composite: by the braid-word lemma through reification. -/
def closeBlockInterchangeByWord (g : MVarId) (cell : Expr) : TacticM Bool := do
  let args := cell.getAppArgs; let k := args.size
  if k < 2 then return false
  let f := args[k-2]!; let h := args[k-1]!
  if ← attempt "reify-snd" (do
      let w ← reifyWord h
      let pf ← mkAppM `Cattrace.isCast_blockInterchange_of_eval_snd #[f, w, ← evalEq w h]
      let gs ← g.apply pf; unless gs.isEmpty do throwError "closeBlockInterchangeByWord: goals left") then return true
  attempt "reify-fst" (do
      let w ← reifyWord f
      let pf ← mkAppM `Cattrace.isCast_blockInterchange_of_eval_fst #[w, ← evalEq w f, h]
      let gs ← g.apply pf; unless gs.isEmpty do throwError "closeBlockInterchangeByWord: goals left")
where
  /-- `w.eval = g` by the equation lemmas of `Word.eval`/`Obj.eval` (`simp only`), never by `whnf` of the structural recursion. -/
  evalEq (w g : Expr) : TacticM Expr := do
    let lhs ← mkAppM `Cattrace.BraidedMonoidalBicategory.Word.eval #[w]
    let ty ← mkEq lhs g
    let m ← mkFreshExprMVar ty
    let goals ← getGoals
    try
      setGoals [m.mvarId!]
      let we := mkIdent `Cattrace.BraidedMonoidalBicategory.Word.eval; let oe := mkIdent `Cattrace.BraidedMonoidalBicategory.Obj.eval
      evalTactic (← `(tactic| simp only [$we:ident, $oe:ident]))
      unless (← getUnsolvedGoals).isEmpty do evalTactic (← `(tactic| rfl))
      unless (← getUnsolvedGoals).isEmpty do throwError "evalEq: not closed"
      setGoals goals; instantiateMVars m
    catch ex => setGoals goals; throw ex

partial def go (depth : Nat) (g : MVarId) : TacticM Unit := do
  if depth > 400 then throwError "kit_closure: depth exceeded"
  let t ← instantiateMVars (← g.getType)
  -- the head is read syntactically: `IsCastIso` is an `abbrev` for `IsCast e.hom` in the landed `Quasistrict`, so `whnfR` would erase it
  let tR := t.consumeMData
  let fn := tR.getAppFn
  let args := tR.getAppArgs
  unless fn.isConstOf `Cattrace.IsCastIso || fn.isConstOf `Cattrace.IsCast do
    if ← dischargeSide g then return
    throwError "kit_closure: not a cast goal: {t}"
  let isIso := fn.isConstOf `Cattrace.IsCastIso
  let e := args.back!
  -- 1. an assumption closes the goal
  if (← try g.assumption; pure true catch _ => pure false) then return
  -- 2. structural dispatch on the head of `e`
  let step (lem : Name) : TacticM Unit := do
    let gs ← applyConst g lem
    gs.forM (go (depth + 1))
  let eFn := e.getAppFn
  match eFn with
  | .const n _ =>
    if isIso then
      if n == ``CategoryTheory.Iso.trans then step `Cattrace.IsCastIso.trans
      else if n == ``CategoryTheory.Iso.symm then step `Cattrace.IsCastIso.symm
      else if n == ``CategoryTheory.Iso.refl then step `Cattrace.IsCastIso.refl
      else if n == ``CategoryTheory.eqToIso then step `Cattrace.IsCastIso.eqToIso
      else if n == ``CategoryTheory.Bicategory.whiskerLeftIso then step `Cattrace.IsCastIso.whiskerLeftIso
      else if n == ``CategoryTheory.Bicategory.whiskerRightIso then step `Cattrace.IsCastIso.whiskerRightIso
      else if n == ``CategoryTheory.Bicategory.associator then step `Cattrace.IsCastIso.associator
      else if n == ``CategoryTheory.Bicategory.leftUnitor then step `Cattrace.IsCastIso.leftUnitor
      else if n == ``CategoryTheory.Bicategory.rightUnitor then step `Cattrace.IsCastIso.rightUnitor
      else if n == ``CategoryTheory.PrelaxFunctor.map₂Iso then
        step `Cattrace.MonoidalBicategory.IsCastIso.tensor_map₂_prod
      else if n == ``CategoryTheory.Functor.mapIso then
        -- `(F.mapFunctor a b).mapIso (Iso.prod e e')` is `⊗.map₂Iso (Iso.prod e e')` (G1's `tensor_map₂_prod`); else a hom-functor carries a cast
        unless ← attempt "tensor_map₂_prod" (step `Cattrace.MonoidalBicategory.IsCastIso.tensor_map₂_prod) do step `Cattrace.IsCastIso.functor_mapIso
      else if n == ``CategoryTheory.bicategoricalIsoComp || n == ``CategoryTheory.BicategoricalCoherence.iso then
        -- unfold the glue: `e ≪≫ ⊗𝟙 ≪≫ e'`, and a coherence instance's `iso` field to its associators/unitors
        let some e' ← unfoldStep e | throwError "kit_closure: cannot unfold {e}"
        let t' := mkAppN fn (args.pop.push e')
        let g' ← g.replaceTargetDefEq t'
        go (depth + 1) g'
      else
        -- a named cell: `isCast_<head>` (or its specializations / `_of` form) by name, else unfold one step
        let s := n.components.getLast!.toString
        let mut done := false
        for cand in alternatives s e.getAppArgs do
          if done then continue
          match ← resolveLemma? cand with
          | none => pure ()
          | some lem =>
            -- default transparency (an instance path or an implicit 1-cell may differ from the lemma's up to unfolding); the heartbeat
            -- budget of `attempt` bounds a lemma of another shape whose unification would unfold a deep cell
            if ← attempt cand (do let gs ← applyConst g lem; gs.forM (go (depth + 1))) then done := true
        if !done && s == "blockInterchange" then
          if ← closeBlockInterchangeByWord g e then done := true
        if !done && s == "blockInterchange" then
          -- a COMPOSITE slot (G1's S34.N5: `blockInterchange (eqToHom _ ≫ braid _ _) F`): the landed `blockInterchange_comp_left_hom` /
          -- `_comp_right_hom` (NecklaceSigma.Basic) write the hom as the two interchangers between tensorators and associators; the goal is
          -- taken to the hom level (`IsCastIso e` is `IsCast e.hom`), rewritten, and the factors closed by recursion
          let cargs := e.getAppArgs; let ck := cargs.size
          if ck ≥ 2 then
            let f₀ := cargs[ck-2]!; let h₀ := cargs[ck-1]!
            let lem? : Option Name :=
              if f₀.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.comp then some `Cattrace.MonoidalBicategory.blockInterchange_comp_left_hom
              else if h₀.getAppFn.isConstOf ``CategoryTheory.CategoryStruct.comp then some `Cattrace.MonoidalBicategory.blockInterchange_comp_right_hom
              else none
            if let some lem := lem? then
              if (← getEnv).contains lem then
                if ← attempt "blockInterchange-comp" (do
                    let homE ← mkAppM ``CategoryTheory.Iso.hom #[e]
                    let g' ← g.replaceTargetDefEq (mkAppN (mkConst `Cattrace.IsCast fn.constLevels!) (args.pop.push homE))
                    let goals ← getGoals
                    setGoals [g']
                    evalTactic (← `(tactic| rw [$(mkIdent lem):ident]))
                    let gs ← getUnsolvedGoals
                    setGoals goals
                    gs.forM (go (depth + 1))) then done := true
        if !done then
          match ← unfoldStep e with
          | some e' =>
            let g' ← g.replaceTargetDefEq (mkAppN fn (args.pop.push e'))
            go (depth + 1) g'
          | none => throwError "kit_closure: no lemma isCast_{s} for the cell {e}"
    else
      -- hom level
      if n == ``CategoryTheory.Iso.hom then
        -- `IsCast e.hom` is `IsCastIso e` by definition
        let iso := e.getAppArgs.back!
        let lvls := fn.constLevels!
        let t' := mkAppN (mkConst `Cattrace.IsCastIso lvls) (args.pop.pop.pop.push iso)
        -- IsCastIso {X Y} {f g} (e); IsCast {X Y} {f g} (θ): same first arguments
        let g' ← g.replaceTargetDefEq (mkAppN (mkConst `Cattrace.IsCastIso lvls) ((args.pop).push iso))
        let _ := t'
        go (depth + 1) g'
      else if n == ``CategoryTheory.Iso.inv then step `Cattrace.IsCastIso.inv
      else if n == ``CategoryTheory.CategoryStruct.comp then step `Cattrace.IsCast.comp
      else if n == ``CategoryTheory.CategoryStruct.id then step `Cattrace.IsCast.id
      else if n == ``CategoryTheory.eqToHom then step `Cattrace.IsCast.eqToHom
      else if n == ``CategoryTheory.Bicategory.whiskerLeft then step `Cattrace.IsCast.whiskerLeft
      else if n == ``CategoryTheory.Bicategory.whiskerRight then step `Cattrace.IsCast.whiskerRight
      else if n == ``CategoryTheory.PrelaxFunctorStruct.map₂ then
        step `Cattrace.IsCast.map₂
      else
        let some e' ← unfoldStep e | throwError "kit_closure: no rule for the 2-cell {e}"
        let g' ← g.replaceTargetDefEq (mkAppN fn (args.pop.push e'))
        go (depth + 1) g'
  | .proj S idx x =>
    -- a projection of a structure that is not a constructor: `x.hom` (`Iso`, field 0) is the iso goal; `(tensorFun B).map₂ η`,
    -- `(tensorFun B).mapComp f g`, `(tensorFun B).mapId P`, a unit/counit field of an adjoint equivalence, a coherence instance's `iso`
    -- are closed by the kit's lemmas (`apply` unifies the projection with the lemma's projection-function form), else unfolded
    if S == ``CategoryTheory.Iso && idx == 0 && !isIso && args.size ≥ 1 then
      let g' ← g.replaceTargetDefEq (mkAppN (mkConst `Cattrace.IsCastIso fn.constLevels!) (args.pop.push x))
      go (depth + 1) g'
    else
      let isPairs := args.size ≥ 2 && (pairOf? args[args.size-2]!).isSome && (pairOf? args[args.size-1]!).isSome
      let cands : List String :=
        if isIso && isPairs then mapCompAlternatives args   -- a tensorator written as a projection
        else if isIso then ["IsCastIso.tensor_map₂_prod", "isCast_mapId", "isCast_lunitEquiv_unit", "isCast_lunitEquiv_counit",
          "isCast_runitEquiv_unit", "isCast_runitEquiv_counit", "isCast_assocUnit", "isCast_assocCounit"]
        else ["IsCast.map₂"]
      let mut done := false
      for cand in cands do
        if done then continue
        match ← resolveLemma? cand with
        | none => pure ()
        | some lem =>
          if ← attempt cand (do let gs ← applyConst g lem; gs.forM (go (depth + 1))) then done := true
      if !done then
        let some e' ← unfoldStep e | throwError "kit_closure: no rule for the projection cell {e}"
        let g' ← g.replaceTargetDefEq (mkAppN fn (args.pop.push e'))
        go (depth + 1) g'
  | _ =>
    -- a lambda or a variable at the head: unfold one step and retry
    let some e' ← unfoldStep e | throwError "kit_closure: the cell is not an application: {e}"
    let g' ← g.replaceTargetDefEq (mkAppN fn (args.pop.push e'))
    go (depth + 1) g'

end Cattrace.CastClosure

/-- The closure tactic of the cast kit (see the module docstring). -/
elab "kit_closure" : tactic => do
  let g ← getMainGoal
  Cattrace.CastClosure.go 0 g
  replaceMainGoal []

/-! ### The second hand's `kit_cast [named cells]` (simp-indexed closure) and its fixed helpers

v3 (2026-10-31 04:45Z, G3's and G1's findings): `kit_closure` dispatches a `Word.eval` slot of `blockInterchange` to the landed
`isCast_blockInterchange_eval` / `isCast_blockInterchange_eval_snd` (XiRebrConjCastIc/Ic2) and `reifyWord` reads a literal `Word.eval w` as `w`
(the leaf `blockInterchange u.eval v.eval`); a COMPOSITE slot (`blockInterchange (eqToHom _ ≫ braid _ _) F`) is rewritten by the landed
`blockInterchange_comp_left_hom` / `_right_hom` (NecklaceSigma.Basic, when imported) and the factors closed by recursion.
v2 (2026-10-31 01:20Z, G3's finding): `isCast_blockInterchange_assoc_fst` / `_assocInv_fst` are stated with distinct binders
`(X Y Z : B) {W W' : B} (g : W ⟶ W')` — the landed v1 shadowed `Y` and covered only the case where the associator's middle factor is `g`'s source.

Pasted from `lean/.sandbox/G4/xi/a65b/kit_proofs/splice/TacticBlock.lean` (md5 3ff7ede1) on the lead's decision of 2026-10-30 22:20Z: the
three engine cells of `Chains` (`isCast_srcAcrossWL₀''`, `isCast_srcAcrossWg`, `isCast_sinkAcrossZF`) are proved with it. The helpers
`isCast_blockInterchange_assoc*_*`, `isCast_braidNat_idTensor_fst`, `IsCastIso.functor_mapIso` and the cast-pair tensorators
`isCast_tensor_mapComp_id_eqToHom_fst` / `_eqToHom_id_snd` are the ones `kit_closure` dispatches to (the core's former copies are gone). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## The cast kit's tactic `kit_cast [named cells]` and its fixed helpers (G4 SqB hand, 2026-10-30)

Paste into `NecklaceCasts/Tactic.lean` (needs G1's `Quasistrict`, G3's `QuasistrictCastsG3`, G2's `XiUnitLeafCasts` imported, `open
MonoidalBicategory BraidedMonoidalBicategory`, and the local instances `MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`). -/

/-- The tensorator at `(U_X, cast), (f, U)` is a cast (the Σ-shape with a cast 1-cell: `subst`, then cubical). -/
theorem isCast_tensor_mapComp_id_eqToHom_fst {X Y Y' X' : B} (q : Y = Y') (f : X ⟶ X') :
    IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ eqToHom q) (f ×ₘ 𝟙 Y')) := by
  subst q; exact isCast_tensor_mapComp_cubical_snd _ _ _
/-- The tensorator at `(cast, U_Y), (U, g)` is a cast. -/
theorem isCast_tensor_mapComp_eqToHom_id_snd {X X' Y Y' : B} (p : X = X') (g : Y ⟶ Y') :
    IsCastIso ((tensorFun B).mapComp (eqToHom p ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)) := by
  subst p; exact isCast_tensor_mapComp_cubical_fst _ _ _


/-- `braidNat (U_Y ⊗ U_Z) g` is a cast: `U_Y ⊗ U_Z = U_{Y ⊗ Z}` (`tensor_map_id`), then QS.2. -/
theorem isCast_braidNat_idTensor_fst {Y Z X X' : B} (g : X ⟶ X') : IsCastIso (braidNat (𝟙 Y ⊗ₘ 𝟙 Z) g) := by
  have e : (𝟙 Y ⊗ₘ 𝟙 Z : Y ⊗ Z ⟶ Y ⊗ Z) = 𝟙 (Y ⊗ Z) := MonoidalBicategory.tensor_map_id (Y, Z)
  rw [e]; exact isCast_braidNat_id_fst g

/-! The coherence isos `⊗𝟙` of Mathlib's remaining `BicategoricalCoherence` instances are casts in a strict 2-category (G1 has
`coherence_refl`, `coherence_whiskerLeft`, `coherence_whiskerRight`); stated with the instance explicit so that they are rewrite rules. -/
theorem IsCastIso.coherence_tensorRight {a b : B} (f : a ⟶ b) (g : b ⟶ b) [BicategoricalCoherence (𝟙 b) g]
    (hc : IsCastIso (⊗𝟙 : 𝟙 b ≅ g)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a b f (f ≫ g) (BicategoricalCoherence.tensorRight f g)) :=
  (IsCastIso.rightUnitor f).symm.trans (hc.whiskerLeftIso f)
theorem IsCastIso.coherence_tensorRight' {a b : B} (f : a ⟶ b) (g : b ⟶ b) [BicategoricalCoherence g (𝟙 b)]
    (hc : IsCastIso (⊗𝟙 : g ≅ 𝟙 b)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a b (f ≫ g) f (BicategoricalCoherence.tensorRight' f g)) :=
  (hc.whiskerLeftIso f).trans (IsCastIso.rightUnitor f)
theorem IsCastIso.coherence_left {a b : B} (f g : a ⟶ b) [BicategoricalCoherence f g] (hc : IsCastIso (⊗𝟙 : f ≅ g)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a b (𝟙 a ≫ f) g (BicategoricalCoherence.left f g)) :=
  (IsCastIso.leftUnitor f).trans hc
theorem IsCastIso.coherence_left' {a b : B} (f g : a ⟶ b) [BicategoricalCoherence f g] (hc : IsCastIso (⊗𝟙 : f ≅ g)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a b f (𝟙 a ≫ g) (BicategoricalCoherence.left' f g)) :=
  hc.trans (IsCastIso.leftUnitor g).symm
theorem IsCastIso.coherence_right {a b : B} (f g : a ⟶ b) [BicategoricalCoherence f g] (hc : IsCastIso (⊗𝟙 : f ≅ g)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a b (f ≫ 𝟙 b) g (BicategoricalCoherence.right f g)) :=
  (IsCastIso.rightUnitor f).trans hc
theorem IsCastIso.coherence_right' {a b : B} (f g : a ⟶ b) [BicategoricalCoherence f g] (hc : IsCastIso (⊗𝟙 : f ≅ g)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a b f (g ≫ 𝟙 b) (BicategoricalCoherence.right' f g)) :=
  hc.trans (IsCastIso.rightUnitor g).symm
theorem IsCastIso.coherence_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d)
    [BicategoricalCoherence (f ≫ g ≫ h) i] (hc : IsCastIso (⊗𝟙 : f ≫ g ≫ h ≅ i)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a d ((f ≫ g) ≫ h) i (BicategoricalCoherence.assoc f g h i)) :=
  (IsCastIso.associator f g h).trans hc
theorem IsCastIso.coherence_assoc' {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : a ⟶ d)
    [BicategoricalCoherence i (f ≫ g ≫ h)] (hc : IsCastIso (⊗𝟙 : i ≅ f ≫ g ≫ h)) :
    IsCastIso (@BicategoricalCoherence.iso B _ a d i ((f ≫ g) ≫ h) (BicategoricalCoherence.assoc' f g h i)) :=
  hc.trans (IsCastIso.associator f g h).symm

/-- `IsCastIso.tensor_map₂_prod` in the two mixed elaboration forms of the hom-categories of `Iso.prod` (one reduced, one by
components), so that `simp`'s index finds the rule whatever form a definition left. -/
theorem IsCastIso.tensor_map₂_prod_rp {X X' Y Y' : B} {a a' : X ⟶ X'} {e : a ≅ a'} {k k' : Y ⟶ Y'} {e' : k ≅ k'}
    (h : IsCastIso e) (h' : IsCastIso e') :
    IsCastIso ((tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k) (g := a' ×ₘ k')
      (Iso.prod (C := X ⟶ X') (D := ((X, Y) : B × B).2 ⟶ ((X', Y') : B × B).2) e e')) :=
  IsCastIso.tensor_map₂_prod h h'
theorem IsCastIso.tensor_map₂_prod_pr {X X' Y Y' : B} {a a' : X ⟶ X'} {e : a ≅ a'} {k k' : Y ⟶ Y'} {e' : k ≅ k'}
    (h : IsCastIso e) (h' : IsCastIso e') :
    IsCastIso ((tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k) (g := a' ×ₘ k')
      (Iso.prod (C := ((X, Y) : B × B).1 ⟶ ((X', Y') : B × B).1) (D := Y ⟶ Y') e e')) :=
  IsCastIso.tensor_map₂_prod h h'

/-! `blockInterchange` with a structural 1-cell (`a`, `a•`, `L`, `L•`, `R`, `R•`, all `eqToHom` in the quasistrict structure, GM2) in either
slot: the eqToHom rules of G1 after rewriting the letter. -/
theorem isCast_blockInterchange_assoc_fst (X Y Z : B) {W W' : B} (g : W ⟶ W') : IsCastIso (blockInterchange (assoc X Y Z) g) := by
  rw [assoc_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g
theorem isCast_blockInterchange_assoc_snd {X₀ X₀' : B} (f : X₀ ⟶ X₀') (X Y Z : B) : IsCastIso (blockInterchange f (assoc X Y Z)) := by
  rw [assoc_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _
theorem isCast_blockInterchange_assocInv_fst (X Y Z : B) {W W' : B} (g : W ⟶ W') : IsCastIso (blockInterchange (assocInv X Y Z) g) := by
  rw [assocInv_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g
theorem isCast_blockInterchange_assocInv_snd {X₀ X₀' : B} (f : X₀ ⟶ X₀') (X Y Z : B) : IsCastIso (blockInterchange f (assocInv X Y Z)) := by
  rw [assocInv_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _
theorem isCast_blockInterchange_lunit_fst (X : B) {Y Y' : B} (g : Y ⟶ Y') : IsCastIso (blockInterchange (lunit X) g) := by
  rw [lunit_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g
theorem isCast_blockInterchange_lunit_snd {X₀ X₀' : B} (f : X₀ ⟶ X₀') (X : B) : IsCastIso (blockInterchange f (lunit X)) := by
  rw [lunit_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _
theorem isCast_blockInterchange_lunitInv_fst (X : B) {Y Y' : B} (g : Y ⟶ Y') : IsCastIso (blockInterchange (lunitInv X) g) := by
  rw [lunitInv_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g
theorem isCast_blockInterchange_lunitInv_snd {X₀ X₀' : B} (f : X₀ ⟶ X₀') (X : B) : IsCastIso (blockInterchange f (lunitInv X)) := by
  rw [lunitInv_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _
theorem isCast_blockInterchange_runit_fst (X : B) {Y Y' : B} (g : Y ⟶ Y') : IsCastIso (blockInterchange (runit X) g) := by
  rw [runit_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g
theorem isCast_blockInterchange_runit_snd {X₀ X₀' : B} (f : X₀ ⟶ X₀') (X : B) : IsCastIso (blockInterchange f (runit X)) := by
  rw [runit_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _
theorem isCast_blockInterchange_runitInv_fst (X : B) {Y Y' : B} (g : Y ⟶ Y') : IsCastIso (blockInterchange (runitInv X) g) := by
  rw [runitInv_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ g
theorem isCast_blockInterchange_runitInv_snd {X₀ X₀' : B} (f : X₀ ⟶ X₀') (X : B) : IsCastIso (blockInterchange f (runitInv X)) := by
  rw [runitInv_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _

/-- A functor between hom-categories maps casts to casts (`eqToHom_map`). -/
theorem IsCastIso.functor_mapIso {X Y X' Y' : B} (F : (X ⟶ Y) ⥤ (X' ⟶ Y')) {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) :
    IsCastIso (F.mapIso e) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨congrArg F.obj p, by rw [Functor.mapIso_hom, hp, eqToHom_map]⟩

/-- Casts by closure. `kit_cast [c₁, …]`: `simp only` with the closure lemmas, the R0 cells of the quasistrict structure (G1), G2's and
G3's leaves and the named cells `cᵢ` as conditional rewrite rules (`IsCastIso (e ≪≫ e') = True` once both hypotheses are discharged,
recursively), Mathlib's coherence isos `⊗𝟙` by one rule per `BicategoricalCoherence` instance; on failure the structural `apply_rules`
fallback whose leftover goals name the missing cells. -/
syntax "kit_cast" (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma),* "]")? : tactic
macro_rules
  | `(tactic| kit_cast) => `(tactic| kit_cast [IsCastIso.refl])   -- a non-empty list: an empty splice before the fixed rules misparses
  | `(tactic| kit_cast [$ts,*]) => do
    -- the named cells as terms for the `apply_rules` fallback (a plain `simpLemma` is `(pre|post)? (←)? term`: the term is its third child)
    let terms : Array (TSyntax `term) := ts.getElems.filterMap fun a =>
      if a.raw.isOfKind ``Lean.Parser.Tactic.simpLemma then some ⟨a.raw[2]⟩ else none
    let args ← terms.mapM fun t => `(Lean.Parser.Tactic.SolveByElim.arg| $t:term)
    `(tactic| first
      | (simp (config := { maxDischargeDepth := 500 }) only [$ts,*,
      IsCastIso.trans, IsCastIso.symm, IsCastIso.refl, IsCastIso.eqToIso, IsCastIso.whiskerLeftIso,
      IsCastIso.whiskerRightIso, IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor,
      IsCastIso.tensor_map₂_prod, IsCastIso.bicategoricalIsoComp, IsCastIso.coherence_refl,
      IsCastIso.coherence_whiskerLeft, IsCastIso.coherence_whiskerRight, isCast_assocNat, isCast_assocInvNat,
      isCast_assocUnit, isCast_assocCounit, isCast_lunitNat, isCast_runitNat, isCast_lunitEquiv_unit,
      isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_tensorLeftComp,
      isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃, isCast_tensorIdLeft,
      isCast_tensorIdRight, isCast_mapId, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_braidNat_id_id,
      isCast_braidNat_eqToHom_fst, isCast_braidNat_eqToHom_snd, isCast_syllepsis, isCast_hexR, isCast_hexS,
      isCast_hexSVarFirst, isCast_pentagonator, isCast_pentRev, isCast_leftTwoUnitor, isCast_middleTwoUnitor,
      isCast_rightTwoUnitor, isCast_varSrcFirst, isCast_varTgtFirst, isCast_varSrcLast, isCast_varTgtLast,
      isCast_fullMate, isCast_compUnit₂, isCast_compCounit₂, isCast_whiskerLeftEquivUnit,
      isCast_whiskerLeftEquivCounit, isCast_whiskerRightEquivUnit, isCast_whiskerRightEquivCounit,
      isCast_blockInterchange_id_fst, isCast_blockInterchange_id_snd, isCast_blockInterchange_braid_fst,
      isCast_blockInterchange_braid_snd, isCast_blockInterchange_eqToHom_fst, isCast_blockInterchange_eqToHom_snd,
      isCast_interchanger_id_fst, isCast_interchanger_id_snd, isCast_interchanger_eqToHom_fst,
      isCast_interchanger_eqToHom_snd, isCast_interchanger_braid_fst, isCast_interchanger_braid_snd,
      isCast_tensor_mapComp_cubical_fst, isCast_tensor_mapComp_cubical_snd, isCast_tensor_mapComp_braid_fst,
      isCast_tensor_mapComp_braid_snd, isCast_unitBlockMerge_of, isCast_blockUnitMerge_of, isCast_tlWhisk,
      isCast_trWhisk, isCast_tlComp₁₂, isCast_trComp₁₂, isCast_leftTwoUnitorAssocInv, isCast_rightTwoUnitorAssocInv,
      isCast_hexRVar₁, isCast_hexSVarLast, isCast_hexSVar₁, xqs_isCast_lunitInvNaturality,
      xqs_isCast_runitInvNaturality, xqs_isCast_tlComp₂₁, xqs_isCast_trComp₂₁, xqs_isCast_tensorLeftIso₁₂,
      xqs_isCast_tensorRightIso₁₂, xqs_isCast_lunitAssocInv, xqs_isCast_lunitInvTensor, xqs_isCast_lunitInvTensor',
      xqs_isCast_middleTwoUnitorMirror, xqs_isCast_middleTwoUnitorRev, xqs_isCast_middleTwoUnitorRev',
      xqs_isCast_runitInvOfTensor, xqs_isCast_braidUnitZetaChi, xqs_isCast_braidUnitUChi,
      xqs_isCast_braidUnitZetaPhiIso, xqs_isCast_braidUnitZetaPsiIso, xqs_isCast_braidUnitUPhiIso,
      xqs_isCast_braidUnitUPsiIso,  isCast_tensor_mapComp_id_eqToHom_fst,
      isCast_tensor_mapComp_eqToHom_id_snd, isCast_mapComp_id_right, isCast_mapComp_id_left,
      isCast_braidNat_idTensor_fst, IsCastIso.coherence_tensorRight, IsCastIso.coherence_tensorRight',
      IsCastIso.coherence_left, IsCastIso.coherence_left', IsCastIso.coherence_right, IsCastIso.coherence_right',
      IsCastIso.coherence_assoc, IsCastIso.coherence_assoc', IsCastIso.tensor_map₂_prod_rp,
      IsCastIso.tensor_map₂_prod_pr]; done)
      | (with_reducible apply_rules (maxDepth := 4000) [$args,*,
      IsCastIso.trans, IsCastIso.symm, IsCastIso.refl, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso,
      IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.tensor_map₂_prod,
       IsCastIso.bicategoricalIsoComp, IsCastIso.coherence_refl,
      IsCastIso.coherence_whiskerLeft, IsCastIso.coherence_whiskerRight, IsCastIso.coherence_tensorRight,
      IsCastIso.coherence_tensorRight', IsCastIso.coherence_left, IsCastIso.coherence_left',
      IsCastIso.coherence_right, IsCastIso.coherence_right', IsCastIso.coherence_assoc, IsCastIso.coherence_assoc',
      isCast_tlWhisk, isCast_trWhisk, isCast_tlComp₁₂, isCast_trComp₁₂, xqs_isCast_tlComp₂₁, xqs_isCast_trComp₂₁,
      isCast_whiskerLeftEquivUnit, isCast_whiskerLeftEquivCounit, isCast_whiskerRightEquivUnit,
      isCast_whiskerRightEquivCounit, isCast_unitBlockMerge_of, isCast_blockUnitMerge_of, isCast_varSrcFirst,
      isCast_varTgtFirst, isCast_varSrcLast, isCast_varTgtLast, isCast_fullMate, isCast_compUnit₂, isCast_compCounit₂]
         all_goals (simp (config := { maxDischargeDepth := 500 }) only [$ts,*,
      IsCastIso.trans, IsCastIso.symm, IsCastIso.refl, IsCastIso.eqToIso, IsCastIso.whiskerLeftIso,
      IsCastIso.whiskerRightIso, IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor,
      IsCastIso.tensor_map₂_prod, IsCastIso.bicategoricalIsoComp, IsCastIso.coherence_refl,
      IsCastIso.coherence_whiskerLeft, IsCastIso.coherence_whiskerRight, isCast_assocNat, isCast_assocInvNat,
      isCast_assocUnit, isCast_assocCounit, isCast_lunitNat, isCast_runitNat, isCast_lunitEquiv_unit,
      isCast_lunitEquiv_counit, isCast_runitEquiv_unit, isCast_runitEquiv_counit, isCast_tensorLeftComp,
      isCast_tensorRightComp, isCast_tensorLeftComp₃, isCast_tensorRightComp₃, isCast_tensorIdLeft,
      isCast_tensorIdRight, isCast_mapId, isCast_braidNat_id_fst, isCast_braidNat_id_snd, isCast_braidNat_id_id,
      isCast_braidNat_eqToHom_fst, isCast_braidNat_eqToHom_snd, isCast_syllepsis, isCast_hexR, isCast_hexS,
      isCast_hexSVarFirst, isCast_pentagonator, isCast_pentRev, isCast_leftTwoUnitor, isCast_middleTwoUnitor,
      isCast_rightTwoUnitor, isCast_varSrcFirst, isCast_varTgtFirst, isCast_varSrcLast, isCast_varTgtLast,
      isCast_fullMate, isCast_compUnit₂, isCast_compCounit₂, isCast_whiskerLeftEquivUnit,
      isCast_whiskerLeftEquivCounit, isCast_whiskerRightEquivUnit, isCast_whiskerRightEquivCounit,
      isCast_blockInterchange_id_fst, isCast_blockInterchange_id_snd, isCast_blockInterchange_braid_fst,
      isCast_blockInterchange_braid_snd, isCast_blockInterchange_eqToHom_fst, isCast_blockInterchange_eqToHom_snd,
      isCast_interchanger_id_fst, isCast_interchanger_id_snd, isCast_interchanger_eqToHom_fst,
      isCast_interchanger_eqToHom_snd, isCast_interchanger_braid_fst, isCast_interchanger_braid_snd,
      isCast_tensor_mapComp_cubical_fst, isCast_tensor_mapComp_cubical_snd, isCast_tensor_mapComp_braid_fst,
      isCast_tensor_mapComp_braid_snd, isCast_unitBlockMerge_of, isCast_blockUnitMerge_of, isCast_tlWhisk,
      isCast_trWhisk, isCast_tlComp₁₂, isCast_trComp₁₂, isCast_leftTwoUnitorAssocInv, isCast_rightTwoUnitorAssocInv,
      isCast_hexRVar₁, isCast_hexSVarLast, isCast_hexSVar₁, xqs_isCast_lunitInvNaturality,
      xqs_isCast_runitInvNaturality, xqs_isCast_tlComp₂₁, xqs_isCast_trComp₂₁, xqs_isCast_tensorLeftIso₁₂,
      xqs_isCast_tensorRightIso₁₂, xqs_isCast_lunitAssocInv, xqs_isCast_lunitInvTensor, xqs_isCast_lunitInvTensor',
      xqs_isCast_middleTwoUnitorMirror, xqs_isCast_middleTwoUnitorRev, xqs_isCast_middleTwoUnitorRev',
      xqs_isCast_runitInvOfTensor, xqs_isCast_braidUnitZetaChi, xqs_isCast_braidUnitUChi,
      xqs_isCast_braidUnitZetaPhiIso, xqs_isCast_braidUnitZetaPsiIso, xqs_isCast_braidUnitUPhiIso,
      xqs_isCast_braidUnitUPsiIso,  isCast_tensor_mapComp_id_eqToHom_fst,
      isCast_tensor_mapComp_eqToHom_id_snd, isCast_mapComp_id_right, isCast_mapComp_id_left,
      isCast_braidNat_idTensor_fst, IsCastIso.coherence_tensorRight, IsCastIso.coherence_tensorRight',
      IsCastIso.coherence_left, IsCastIso.coherence_left', IsCastIso.coherence_right, IsCastIso.coherence_right',
      IsCastIso.coherence_assoc, IsCastIso.coherence_assoc', IsCastIso.tensor_map₂_prod_rp,
      IsCastIso.tensor_map₂_prod_pr]; done)))

end Cattrace
