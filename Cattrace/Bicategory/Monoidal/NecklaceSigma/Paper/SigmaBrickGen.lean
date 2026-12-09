import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.BlockInterchangeGenHom

/-!
# The core-instance encoding kit, layer W (module 4o): the Σ brick at a general first cell — the engine of the per-kind family (W4o)

`blockInterchange_inv_heq`/`blockInterchange_hom_heq` are stated for a BOX `c₁ : J.obj x ⟶ J.obj x'`. Their proofs never use the strand:
restated here for any `c₁ : X ⟶ X'` with `X = tS (inputs e₁)`, `X' = tS (outputs e₁)` propositionally — a source, a sink or a box — and any
`k : Y ⟶ Y'` with `Y = tS (G ++ inputs e₂ ++ ρ₀)`, `Y' = tS (G ++ outputs e₂ ++ ρ₀)` (the bare sink `R ⟶ unitObj B` of a top kind) as
`sigmaBrick_inv_heq`/`sigmaBrick_hom_heq`. Every per-kind lemma is then: the kind's brick is `Σ c₁ k` under `HEqCell` (its K row,
Swaps.lean, with the unitors/associators cast), carried through the nest by `wrapIso_hom_cell_congr`/`wrapIso_inv_cell_congr`, then the
engine. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The nest carries `HEqCell` -/

/-- `wrapHom` congruence under `HEq`. -/
theorem wrapHom_heq_congr (obj : Strand m → B) (Wl : List (Strand m)) {Y Z Y₀ Z₀ : B} (hY : Y = Y₀) (hZ : Z = Z₀)
    {f : Y ⟶ Z} {f₀ : Y₀ ⟶ Z₀} (hf : HEq f f₀) : HEq (wrapHom obj Wl f) (wrapHom obj Wl f₀) := by
  subst hY hZ; cases eq_of_heq hf; rfl

/-- The nest of two bricks with heterogeneously equal boundary 1-cells and cells (homs). -/
theorem wrapIso_hom_cell_congr (obj : Strand m → B) (Wl : List (Strand m)) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B}
    (hY : Y = Y₀) (hZ : Z = Z₀) (hZ' : Z' = Z₀') (hW : W = W₀)
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    (ha : HEq a a₀) (hb : HEq b b₀) (ha' : HEq a' a₀') (hb' : HEq b' b₀') {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEq σ.hom e.hom) : HEqCell (wrapIso obj Wl σ).hom (wrapIso obj Wl e).hom := by
  induction Wl with
  | nil =>
    subst hY hZ hZ' hW; cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq ha'; cases eq_of_heq hb'
    exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, h⟩
  | cons w Wl ih =>
    exact tlComp₂₂_cell_congr (obj w) (congrArg (wrapObj obj Wl) hY) (congrArg (wrapObj obj Wl) hZ) (congrArg (wrapObj obj Wl) hZ')
      (congrArg (wrapObj obj Wl) hW) (wrapHom_heq_congr obj Wl hY hZ ha) (wrapHom_heq_congr obj Wl hZ hW hb)
      (wrapHom_heq_congr obj Wl hY hZ' ha') (wrapHom_heq_congr obj Wl hZ' hW hb') ih.hθ

/-- The same for the inverses. -/
theorem wrapIso_inv_cell_congr (obj : Strand m → B) (Wl : List (Strand m)) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B}
    (hY : Y = Y₀) (hZ : Z = Z₀) (hZ' : Z' = Z₀') (hW : W = W₀)
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    (ha : HEq a a₀) (hb : HEq b b₀) (ha' : HEq a' a₀') (hb' : HEq b' b₀') {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEq σ.inv e.inv) : HEqCell (wrapIso obj Wl σ).inv (wrapIso obj Wl e).inv := by
  induction Wl with
  | nil =>
    subst hY hZ hZ' hW; cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq ha'; cases eq_of_heq hb'
    exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, h⟩
  | cons w Wl ih =>
    exact tlComp₂₂_cell_congr_inv (obj w) (congrArg (wrapObj obj Wl) hY) (congrArg (wrapObj obj Wl) hZ) (congrArg (wrapObj obj Wl) hZ')
      (congrArg (wrapObj obj Wl) hW) (wrapHom_heq_congr obj Wl hY hZ ha) (wrapHom_heq_congr obj Wl hZ hW hb)
      (wrapHom_heq_congr obj Wl hY hZ' ha') (wrapHom_heq_congr obj Wl hZ' hW hb') ih.hθ

/-! ### The engine: the Σ brick at a general first cell, both readings -/

/-- **The Σ brick, GENERAL layout, `.inv`** — `blockInterchange_inv_heq` for ANY first cell `c₁ : X ⟶ X'` on objects equal to the
arrangements of `inputs e₁`/`outputs e₁` (`hX₀ hX₀'`: a box `J.obj x`, a source `unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂`, a sink `J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B`) and ANY upper cell
`k : Y ⟶ Y'` on objects equal to the arrangements of the gap, its event and the rest (`hY₀ hY₀'`; `paperObj_eq_tensorStrands` for a paper-typed `k`): the engine of the per-kind family, each kind's brick being `Σ c₁ k` under
`HEqCell` by its K row. The same data as `blockInterchange_inv_heq` with `hX₀ hX₀'` in place of the strand `x` and its two equations. -/
theorem sigmaBrick_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl G ρ₀ : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl G ++ ρ₀)
    (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (hs : α = Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) (ht : ω = Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀))
    {X X' Y Y' : B} (c₁ : X ⟶ X') (k : Y ⟶ Y')
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (blockInterchange c₁ k)).inv)
    (hX₀ : X = tensorStrands J.obj (r.inputs e₁)) (hX₀' : X' = tensorStrands J.obj (r.outputs e₁))
    (hY₀ : Y = tensorStrands J.obj (G ++ r.inputs e₂ ++ ρ₀)) (hY₀' : Y' = tensorStrands J.obj (G ++ r.outputs e₂ ++ ρ₀))
    (hc : HEq c₁ (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) := by
  subst hρ
  -- the objects: paper words against the carrier's arrangements
  have hXin : paperObj J.obj r.wordIn = tensorStrands J.obj r.wordIn := paperObj_eq_tensorStrands J.obj _
  have hXout : paperObj J.obj r.wordOut = tensorStrands J.obj r.wordOut := paperObj_eq_tensorStrands J.obj _
  have hα₀ : paperObj J.obj α = tensorStrands J.obj α := paperObj_eq_tensorStrands J.obj _
  have hω₀ : paperObj J.obj ω = tensorStrands J.obj ω := paperObj_eq_tensorStrands J.obj _
  have hx₀ := hX₀
  have hx₀' := hX₀'
  have hmidL : wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.inputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hmidR : wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.outputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hYw : wrapObjR J.obj Wl (Y) =
      tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hY₀, wrapObjR_tensorStrands, hmidL]
  have hYw' : wrapObjR J.obj Wl (Y') =
      tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) := by
    rw [hY₀', wrapObjR_tensorStrands, hmidR]
  have hs₀ : X ⊗ wrapObjR J.obj Wl (Y) =
      tensorStrands J.obj (r.inputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hx₀, hYw]
  have ht₀ : tensorStrands J.obj (r.outputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) =
      X' ⊗ wrapObjR J.obj Wl (Y') := by
    rw [hx₀', hYw']
  have hsrc : wrapObj J.obj Wl (X) ⊗ Y =
      tensorStrands J.obj (Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObj_tensorStrands, ← tensorStrands_append]
  have hsrc' : wrapObj J.obj Wl (X') ⊗ Y' =
      tensorStrands J.obj (Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObj_tensorStrands, ← tensorStrands_append]
  have htgt : X ⊗ wrapObjR J.obj Wl (Y) =
      tensorStrands J.obj (r.inputs e₁ ++ wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObjR_tensorStrands, ← tensorStrands_append]
  have htgt' : X' ⊗ wrapObjR J.obj Wl (Y') =
      tensorStrands J.obj (r.outputs e₁ ++ wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObjR_tensorStrands, ← tensorStrands_append]
  -- Σ-std with the dissolution's braid words
  have hβ := (IsBraidWord.cast J.toInterp.obj hs).comp
    ((gapWordIn_isBraidWord J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)).comp
      ((IsBraidWord.cast J.obj (congrArg (r.inputs e₁ ++ ·) hmidL)).comp
        (IsBraidWord.whiskerLeft_append J.obj (r.inputs e₁) (rotDown_isBraidWord J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀))))
  have hβ' := (IsBraidWord.whiskerLeft_append J.obj (r.outputs e₁) (rotUp_isBraidWord J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)).comp
    ((IsBraidWord.cast J.obj (congrArg (r.outputs e₁ ++ ·) hmidR.symm)).comp
      ((gapWordOut_isBraidWord J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀)).comp (IsBraidWord.cast J.toInterp.obj ht.symm)))
  have hW := swapCellSp_ofWords_heq p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ (wrapListR Wl G ++ ρ₀) hα hω hin hout disj₁ disj₂ hβ hβ'
  refine ((heq_sigma_suffix p.eval θ (PWord.eval_eq_evalBare q)).symm.trans ?_).trans hW.symm
  -- the brick: dissolved, the wrappers folded into the gap form, the gap form opened between rotDown/rotUp
  have hk' : HEq (wrapHomR J.obj Wl k) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀) :=
    (wrapHomR_heq_congr J.obj Wl hY₀ hY₀' hk).trans (wrapHomR_gapForm_heq J.obj Wl G (J.pcell e₂) ρ₀)
  have hbr : HEqCell (blockInterchange c₁ (wrapHomR J.obj Wl k)).inv
      (blockInterchange (J.toInterp.cell e₁) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)).inv :=
    blockInterchange_inv_cell_congr hx₀ hx₀' hYw hYw' hc hk'
  have hC : CastConj ((𝟙 (tensorStrands J.obj (r.inputs e₁)) ⊗ₘ rotDown J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀) ◁
        ((blockInterchange (J.toInterp.cell e₁) (placedCell J.obj (J.pcell e₂) (wrapListR Wl G ++ ρ₀))).inv ▷
          (𝟙 (tensorStrands J.obj (r.outputs e₁)) ⊗ₘ rotUp J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)))
      (blockInterchange (J.toInterp.cell e₁) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)).inv :=
    CastConj.inv
      (W := whiskerLeftIso (𝟙 (tensorStrands J.obj (r.inputs e₁)) ⊗ₘ rotDown J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀)
        (whiskerRightIso (blockInterchange (J.toInterp.cell e₁) (placedCell J.obj (J.pcell e₂) (wrapListR Wl G ++ ρ₀)))
          (𝟙 (tensorStrands J.obj (r.outputs e₁)) ⊗ₘ rotUp J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)))
      (e := blockInterchange (J.toInterp.cell e₁) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀))
      (blockInterchange_castConj_gapForm (J.toInterp.cell e₁) J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)
  have hbr₂ := HEqCell.of_castConj hC
  have hstd : HEqCell (blockInterchange (J.toInterp.cell e₁) (placedCell J.obj (J.pcell e₂) (wrapListR Wl G ++ ρ₀))).inv
      (standardSwap J.toInterp e₁ e₂ (wrapListR Wl G ++ ρ₀)) := by
    unfold standardSwap
    exact ((HEqCell.strip_conj _ _ _).trans (HEqCell.strip_whisker _ _ _)).symm
  -- the nest dissolved; the casts inserted at the seam between the cores' objects and the arrangements
  have hD := hθ.trans (wrapIso_dissolve_cell_inv J.obj Wl c₁ k)
  have hA : paperObj J.obj α = wrapObj J.obj Wl (X) ⊗ Y := hD.hA
  have hB : paperObj J.obj ω = wrapObj J.obj Wl (X') ⊗ Y' := hD.hB
  have hbrick := hD.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
    (hbr.trans ((HEqCell.strip_whisker hs₀ ht₀ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hbr₂))))))
  -- the step cell against the collapsed form
  have hcell := (HEqCell.whiskerLeft rfl (heq_comp_eqToHom_hom rfl rfl hA (HEq.refl p.eval))
    ((HEqCell.strip_assoc (θ ▷ q.eval)).trans
      (HEqCell.whiskerRight rfl (heq_eqToHom_comp_hom rfl rfl hB.symm (HEq.refl q.eval)) hbrick))).trans
    ((HEqCell.collapse _ _ _ _ _ _ _).trans (HEqCell.collapse₂ _ _ _ _ _))
  -- the two boundary 1-cells against the braid words
  have hP₀ : HEq p.eval (PWord.toChain p).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval p)
  have hQ₀ : HEq q.eval (PWord.toChain q).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval q)
  have hgIn : HEq (gapBraidIn J.obj Wl (X) (Y))
      (gapWordIn J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)) :=
    (gapBraidIn_congr J.obj Wl hx₀ hY₀).trans (gapBraidIn_heq J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀))
  have hgOut : HEq (gapBraidOut J.obj Wl (X') (Y'))
      (gapWordOut J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀)) :=
    (gapBraidOut_congr J.obj Wl hx₀' hY₀').trans (gapBraidOut_heq J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀))
  have hL := heq_prefix_assembly hXin hα₀ hP₀ hA (congrArg (tensorStrands J.obj) hs) hsrc htgt hgIn hs₀
    (congrArg (tensorStrands J.obj) (congrArg (r.inputs e₁ ++ ·) hmidL))
    (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀))
    (𝟙 (tensorStrands J.obj (r.inputs e₁)) ⊗ₘ rotDown J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀)
    (tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm
  have hR := heq_suffix_assembly (tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)))
    (𝟙 (tensorStrands J.obj (r.outputs e₁)) ⊗ₘ rotUp J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)
    (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀)).symm
    (congrArg (tensorStrands J.obj) (congrArg (r.outputs e₁ ++ ·) hmidR.symm)) ht₀ htgt' hsrc' hgOut hB.symm
    (congrArg (tensorStrands J.obj) ht.symm) hω₀ hXout hQ₀
  exact (hcell.trans (HEqCell.whiskerLeft hXin hL (HEqCell.whiskerRight hXout hR hstd))).hθ

/-- **The Σ brick, GENERAL layout, `.hom`** — `blockInterchange_hom_heq` for ANY first cell `c₁ : X ⟶ X'` (`hX₀ hX₀'` as in `sigmaBrick_inv_heq`);
the fwd engine of the per-kind family. -/
theorem sigmaBrick_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl G ρ₀ : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₁) (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₁ ω)
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₂) (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (hf : ℓ i.castSucc = e₂) (hsnd : ℓ i.succ = e₁)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl G ++ ρ₀)
    (hα : α.Perm (windowIn (r := r) e₂ e₁ ρ)) (hω : ω.Perm (windowOut (r := r) e₂ e₁ ρ))
    (hin : (windowIn (r := r) e₂ e₁ ρ).Nodup) (hout : (windowOut (r := r) e₂ e₁ ρ).Nodup)
    (d₁ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) (d₂ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂)
    (hs : α = Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) (ht : ω = Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀))
    {X X' Y Y' : B} (c₁ : X ⟶ X') (k : Y ⟶ Y')
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (blockInterchange c₁ k)).hom)
    (hX₀ : X = tensorStrands J.obj (r.inputs e₁)) (hX₀' : X' = tensorStrands J.obj (r.outputs e₁))
    (hY₀ : Y = tensorStrands J.obj (G ++ r.inputs e₂ ++ ρ₀)) (hY₀' : Y' = tensorStrands J.obj (G ++ r.outputs e₂ ++ ρ₀))
    (hc : HEq c₁ (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) := by
  subst hρ
  -- the objects: paper words against the carrier's arrangements
  have hXin : paperObj J.obj r.wordIn = tensorStrands J.obj r.wordIn := paperObj_eq_tensorStrands J.obj _
  have hXout : paperObj J.obj r.wordOut = tensorStrands J.obj r.wordOut := paperObj_eq_tensorStrands J.obj _
  have hα₀ : paperObj J.obj α = tensorStrands J.obj α := paperObj_eq_tensorStrands J.obj _
  have hω₀ : paperObj J.obj ω = tensorStrands J.obj ω := paperObj_eq_tensorStrands J.obj _
  have hx₀ := hX₀
  have hx₀' := hX₀'
  have hmidL : wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.inputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hmidR : wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.outputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hYw : wrapObjR J.obj Wl (Y) =
      tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hY₀, wrapObjR_tensorStrands, hmidL]
  have hYw' : wrapObjR J.obj Wl (Y') =
      tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) := by
    rw [hY₀', wrapObjR_tensorStrands, hmidR]
  have hs₀ : X ⊗ wrapObjR J.obj Wl (Y) =
      tensorStrands J.obj (r.inputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hx₀, hYw]
  have ht₀ : tensorStrands J.obj (r.outputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) =
      X' ⊗ wrapObjR J.obj Wl (Y') := by
    rw [hx₀', hYw']
  have hsrc : wrapObj J.obj Wl (X) ⊗ Y =
      tensorStrands J.obj (Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObj_tensorStrands, ← tensorStrands_append]
  have hsrc' : wrapObj J.obj Wl (X') ⊗ Y' =
      tensorStrands J.obj (Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObj_tensorStrands, ← tensorStrands_append]
  have htgt : X ⊗ wrapObjR J.obj Wl (Y) =
      tensorStrands J.obj (r.inputs e₁ ++ wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObjR_tensorStrands, ← tensorStrands_append]
  have htgt' : X' ⊗ wrapObjR J.obj Wl (Y') =
      tensorStrands J.obj (r.outputs e₁ ++ wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObjR_tensorStrands, ← tensorStrands_append]
  -- the list equations of the block braid letters (nothing below, nothing above)
  have L₁ : r.inputs e₁ ++ (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) =
      [] ++ (r.inputs e₁ ++ ((r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ [])) := by simp
  have L₂ : [] ++ ((r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.inputs e₁ ++ [])) =
      r.inputs e₂ ++ ((wrapListR Wl G ++ ρ₀) ++ r.inputs e₁) := by simp
  have L₃ : (wrapListR Wl G ++ ρ₀) ++ r.inputs e₁ = [] ++ ((wrapListR Wl G ++ ρ₀) ++ (r.inputs e₁ ++ [])) := by simp
  have L₄ : [] ++ (r.inputs e₁ ++ ((wrapListR Wl G ++ ρ₀) ++ [])) = r.inputs e₁ ++ (wrapListR Wl G ++ ρ₀) := by simp
  have L₅ : r.outputs e₁ ++ (wrapListR Wl G ++ ρ₀) = [] ++ (r.outputs e₁ ++ ((wrapListR Wl G ++ ρ₀) ++ [])) := by simp
  have L₆ : [] ++ ((wrapListR Wl G ++ ρ₀) ++ (r.outputs e₁ ++ [])) = (wrapListR Wl G ++ ρ₀) ++ r.outputs e₁ := by simp
  have L₇ : r.outputs e₂ ++ ((wrapListR Wl G ++ ρ₀) ++ r.outputs e₁) =
      [] ++ ((r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.outputs e₁ ++ [])) := by simp
  have L₈ : [] ++ (r.outputs e₁ ++ ((r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ [])) =
      r.outputs e₁ ++ (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) := by simp
  have L₂' : (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ r.inputs e₁ = [] ++ ((r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.inputs e₁ ++ [])) := by simp
  have L₇' : (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ r.outputs e₁ = [] ++ ((r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.outputs e₁ ++ [])) := by simp
  -- Σ-std with the dissolution's braid words, then the box past the block and the rest back past the box
  have hβ₀ := (IsBraidWord.cast J.toInterp.obj hs).comp
    ((gapWordIn_isBraidWord J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)).comp
      ((IsBraidWord.cast J.obj (congrArg (r.inputs e₁ ++ ·) hmidL)).comp
        (IsBraidWord.whiskerLeft_append J.obj (r.inputs e₁) (rotDown_isBraidWord J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀))))
  have hβ₀' := (IsBraidWord.whiskerLeft_append J.obj (r.outputs e₁) (rotUp_isBraidWord J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)).comp
    ((IsBraidWord.cast J.obj (congrArg (r.outputs e₁ ++ ·) hmidR.symm)).comp
      ((gapWordOut_isBraidWord J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀)).comp (IsBraidWord.cast J.toInterp.obj ht.symm)))
  have hγ₂ := (IsBraidWord.cast J.obj L₃).comp
    ((blockBraidCell_isBraidWord J.obj (wrapListR Wl G ++ ρ₀) (r.inputs e₁) []).comp (IsBraidWord.cast J.obj L₄))
  have hγ₂' := (IsBraidWord.cast J.obj L₅).comp
    ((blockBraidCell_isBraidWord J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀) []).comp (IsBraidWord.cast J.obj L₆))
  have hβ := hβ₀.comp (((IsBraidWord.cast J.obj L₁).comp
    ((blockBraidCell_isBraidWord J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) []).comp (IsBraidWord.cast J.obj L₂))).comp
      (IsBraidWord.whiskerLeft_append J.obj (r.inputs e₂) hγ₂))
  have hβ' := ((IsBraidWord.whiskerLeft_append J.obj (r.outputs e₂) hγ₂').comp
    ((IsBraidWord.cast J.obj L₇).comp
      ((blockBraidCell_isBraidWord J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.outputs e₁) []).comp
        (IsBraidWord.cast J.obj L₈)))).comp hβ₀'
  have hW := swapCellSp_ofWords_heq p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd (wrapListR Wl G ++ ρ₀) hα hω hin hout d₁ d₂ hβ hβ'
  refine ((heq_sigma_suffix p.eval θ (PWord.eval_eq_evalBare q)).symm.trans ?_).trans hW.symm
  -- the brick: dissolved, the wrappers folded into the gap form, the gap form opened between rotDown/rotUp
  have hk' : HEq (wrapHomR J.obj Wl k) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀) :=
    (wrapHomR_heq_congr J.obj Wl hY₀ hY₀' hk).trans (wrapHomR_gapForm_heq J.obj Wl G (J.pcell e₂) ρ₀)
  have hbr : HEqCell (blockInterchange c₁ (wrapHomR J.obj Wl k)).hom
      (blockInterchange (J.toInterp.cell e₁) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)).hom :=
    blockInterchange_hom_cell_congr hx₀ hx₀' hYw hYw' hc hk'
  have hbr₂ := HEqCell.of_castConj
    (blockInterchange_castConj_gapForm (J.toInterp.cell e₁) J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)
  -- the nest dissolved; the casts inserted at the seam between the cores' objects and the arrangements
  have hD := hθ.trans (wrapIso_dissolve_cell J.obj Wl c₁ k)
  have hA : paperObj J.obj α = wrapObj J.obj Wl (X) ⊗ Y := hD.hA
  have hB : paperObj J.obj ω = wrapObj J.obj Wl (X') ⊗ Y' := hD.hB
  have hbrick := hD.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
    (hbr.trans ((HEqCell.strip_whisker hs₀ ht₀ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hbr₂))))))
  -- the step cell against the collapsed form `P'' ◁ (Σ_{box, placed}.hom ▷ Q'')`
  have hcell := (HEqCell.whiskerLeft rfl (heq_comp_eqToHom_hom rfl rfl hA (HEq.refl p.eval))
    ((HEqCell.strip_assoc (θ ▷ q.eval)).trans
      (HEqCell.whiskerRight rfl (heq_eqToHom_comp_hom rfl rfl hB.symm (HEq.refl q.eval)) hbrick))).trans
    ((HEqCell.collapse _ _ _ _ _ _ _).trans (HEqCell.collapse₂ _ _ _ _ _))
  -- the placement's casts, the D-iii move, the rest past the box, the window's placement
  have hs₁ : tensorStrands J.obj (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.inputs e₁) =
      (tensorStrands J.obj (r.inputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.inputs e₁) :=
    congrArg (· ⊗ tensorStrands J.obj (r.inputs e₁)) (tensorStrands_append J.obj _ _)
  have hs₂ : (tensorStrands J.obj (r.inputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.inputs e₁) =
      tensorStrands J.obj (r.inputs e₂) ⊗ (tensorStrands J.obj (wrapListR Wl G ++ ρ₀) ⊗ tensorStrands J.obj (r.inputs e₁)) :=
    tensorObj_assoc _ _ _
  have hs₃ : tensorStrands J.obj (r.inputs e₂) ⊗ (tensorStrands J.obj (r.inputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) =
      tensorStrands J.obj (r.inputs e₂) ⊗ tensorStrands J.obj (r.inputs e₁ ++ (wrapListR Wl G ++ ρ₀)) :=
    congrArg (tensorStrands J.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append J.obj _ _).symm
  have ht₃ : tensorStrands J.obj (r.outputs e₂) ⊗ tensorStrands J.obj (r.outputs e₁ ++ (wrapListR Wl G ++ ρ₀)) =
      tensorStrands J.obj (r.outputs e₂) ⊗ (tensorStrands J.obj (r.outputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) :=
    congrArg (tensorStrands J.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append J.obj _ _)
  have ht₂ : tensorStrands J.obj (r.outputs e₂) ⊗ (tensorStrands J.obj (wrapListR Wl G ++ ρ₀) ⊗ tensorStrands J.obj (r.outputs e₁)) =
      (tensorStrands J.obj (r.outputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.outputs e₁) :=
    (tensorObj_assoc _ _ _).symm
  have ht₁ : (tensorStrands J.obj (r.outputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.outputs e₁) =
      tensorStrands J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.outputs e₁) :=
    congrArg (· ⊗ tensorStrands J.obj (r.outputs e₁)) (tensorStrands_append J.obj _ _).symm
  have hin₁ := blockInterchange_cast_fst_cell_inv (J.toInterp.cell e₂ ⊗ₘ 𝟙 (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)))
    (J.toInterp.cell e₁) (tensorStrands_append J.obj (r.inputs e₂) (wrapListR Wl G ++ ρ₀)) (tensorStrands_append J.obj (r.outputs e₂) (wrapListR Wl G ++ ρ₀)).symm
  have hin₂ := blockInterchange_tensorHom_id_id_tensorHom_cell_inv (J.toInterp.cell e₂) (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) (J.toInterp.cell e₁)
  have hin₃ := blockInterchange_strandBelow_snd_cell_inv (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) (J.toInterp.cell e₂) (J.toInterp.cell e₁)
  have hin₄ := (blockInterchange_cast_snd_cell_inv (J.toInterp.cell e₂) (J.toInterp.cell e₁ ⊗ₘ 𝟙 (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)))
    (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ ρ₀)) (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀)).symm).symm.trans
    (HEqCell.strip_whisker hs₃ ht₃ _).symm
  have hinner : HEqCell (blockInterchange (placedCell J.obj (J.pcell e₂) (wrapListR Wl G ++ ρ₀)) (J.toInterp.cell e₁)).inv _ :=
    hin₁.trans ((HEqCell.strip_whisker hs₁ ht₁ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
      (hin₂.trans ((HEqCell.strip_whisker hs₂ ht₂ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
        (hin₃.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hin₄))))))))))
  have hstd : HEqCell (blockInterchange (J.toInterp.cell e₂) (placed J.toInterp e₁ (wrapListR Wl G ++ ρ₀))).inv
      (standardSwap J.toInterp e₂ e₁ (wrapListR Wl G ++ ρ₀)) := by
    unfold standardSwap
    exact ((HEqCell.strip_conj _ _ _).trans (HEqCell.strip_whisker _ _ _)).symm
  -- (Σ-b): the box past the block, `Σ_{placed, box}.inv`; the braids and casts collapsed into the boundary 1-cells
  have hcell₂ := hcell.trans (HEqCell.whiskerLeft rfl HEq.rfl ((HEqCell.whiskerRight_braid_pair _ _).trans
    (HEqCell.whiskerRight rfl HEq.rfl (blockInterchange_hom_braid_cell _ _))))
  have hcell₃ := (hcell₂.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whisker_assoc _ _ _))).trans
    (HEqCell.comp_whiskerLeft _ _ _).symm
  have hcell₄ := (hcell₃.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hinner))).trans
    ((HEqCell.collapse _ _ _ _ _ _ _).trans (HEqCell.collapse _ _ _ _ _ _ _))
  -- the boundary 1-cells of the inv reading
  have hP₀ : HEq p.eval (PWord.toChain p).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval p)
  have hQ₀ : HEq q.eval (PWord.toChain q).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval q)
  have hgIn : HEq (gapBraidIn J.obj Wl (X) (Y))
      (gapWordIn J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)) :=
    (gapBraidIn_congr J.obj Wl hx₀ hY₀).trans (gapBraidIn_heq J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀))
  have hgOut : HEq (gapBraidOut J.obj Wl (X') (Y'))
      (gapWordOut J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀)) :=
    (gapBraidOut_congr J.obj Wl hx₀' hY₀').trans (gapBraidOut_heq J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀))
  have hL₀ := heq_prefix_assembly hXin hα₀ hP₀ hA (congrArg (tensorStrands J.obj) hs) hsrc htgt hgIn hs₀
    (congrArg (tensorStrands J.obj) (congrArg (r.inputs e₁ ++ ·) hmidL))
    (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀))
    (𝟙 (tensorStrands J.obj (r.inputs e₁)) ⊗ₘ rotDown J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀)
    (tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm
  have hR₀ := heq_suffix_assembly (tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)))
    (𝟙 (tensorStrands J.obj (r.outputs e₁)) ⊗ₘ rotUp J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)
    (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀)).symm
    (congrArg (tensorStrands J.obj) (congrArg (r.outputs e₁ ++ ·) hmidR.symm)) ht₀ htgt' hsrc' hgOut hB.symm
    (congrArg (tensorStrands J.obj) ht.symm) hω₀ hXout hQ₀
  -- the braids against the block braid letters
  have hg₁ : HEq (braid (tensorStrands J.obj (r.inputs e₁)) (tensorStrands J.obj (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))))
      (blockBraidCell J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) []) :=
    blockBraidCell_nil_heq J.obj _ _
  have hg₁' : HEq (braid (tensorStrands J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀))) (tensorStrands J.obj (r.outputs e₁)))
      (blockBraidCell J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.outputs e₁) []) :=
    blockBraidCell_nil_heq J.obj _ _
  have hγ : HEq (braid (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) (tensorStrands J.obj (r.inputs e₁)))
      (eqToHom (congrArg (tensorStrands J.obj) L₃) ≫
        (blockBraidCell J.obj (wrapListR Wl G ++ ρ₀) (r.inputs e₁) [] ≫ eqToHom (congrArg (tensorStrands J.obj) L₄))) :=
    heq_eqToHom_comp_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₃))
      (tensorStrands_append J.obj _ _).symm _
      (heq_comp_eqToHom_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₃))
        ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₄.symm)) _ (blockBraidCell_nil_heq J.obj _ _))
  have hγ' : HEq (braid (tensorStrands J.obj (r.outputs e₁)) (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)))
      (eqToHom (congrArg (tensorStrands J.obj) L₅) ≫
        (blockBraidCell J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀) [] ≫ eqToHom (congrArg (tensorStrands J.obj) L₆))) :=
    heq_eqToHom_comp_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₅))
      (tensorStrands_append J.obj _ _).symm _
      (heq_comp_eqToHom_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₅))
        ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₆.symm)) _ (blockBraidCell_nil_heq J.obj _ _))
  have hg₂ := heq_id_tensorHom_congr (tensorStrands J.obj (r.inputs e₂)) (tensorStrands_append J.obj _ _).symm
    (tensorStrands_append J.obj _ _).symm hγ
  have hg₂' := heq_id_tensorHom_congr (tensorStrands J.obj (r.outputs e₂)) (tensorStrands_append J.obj _ _).symm
    (tensorStrands_append J.obj _ _).symm hγ'
  -- assembly
  refine (hcell₄.trans (HEqCell.whiskerLeft hXin ?hL (HEqCell.whiskerRight hXout ?hR hstd))).hθ
  · exact heq_prefix_assembly_hom hXin (tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm hL₀
      (congrArg (tensorStrands J.obj) L₁) (congrArg (tensorStrands J.obj) L₂)
      ((tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm.trans (congrArg (tensorStrands J.obj) L₁))
      ((tensorStrands_append J.obj (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.inputs e₁)).symm.trans (congrArg (tensorStrands J.obj) L₂')) hg₁ hs₁ hs₂
      (tensorStrands_append J.obj (r.inputs e₂) ((wrapListR Wl G ++ ρ₀) ++ r.inputs e₁))
      (tensorStrands_append J.obj (r.inputs e₂) (r.inputs e₁ ++ (wrapListR Wl G ++ ρ₀))).symm
      (congrArg (tensorStrands J.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append J.obj (wrapListR Wl G ++ ρ₀) (r.inputs e₁)).symm)
      (congrArg (tensorStrands J.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ ρ₀)).symm) hg₂ hs₃
  · exact heq_suffix_assembly_hom ht₃ (tensorStrands_append J.obj (r.outputs e₂) (r.outputs e₁ ++ (wrapListR Wl G ++ ρ₀)))
      (tensorStrands_append J.obj (r.outputs e₂) ((wrapListR Wl G ++ ρ₀) ++ r.outputs e₁)).symm
      (congrArg (tensorStrands J.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀)).symm)
      (congrArg (tensorStrands J.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append J.obj (wrapListR Wl G ++ ρ₀) (r.outputs e₁)).symm) hg₂' ht₂ ht₁
      (congrArg (tensorStrands J.obj) L₇) (congrArg (tensorStrands J.obj) L₈)
      ((tensorStrands_append J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.outputs e₁)).symm.trans (congrArg (tensorStrands J.obj) L₇'))
      ((tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm.trans (congrArg (tensorStrands J.obj) L₈.symm)) hg₁'
      (tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm hXout hR₀

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
