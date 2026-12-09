import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.GapWords
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Suffix

/-!
# The core-instance encoding kit, layer W (module 4m): the blockInterchange kind, GENERAL layout, `.inv` (W4m)

The lower letter (a box `c₁` on the strand `x`) under the common wrapper nest `Wl`, the upper letter `k` separated from it by the gap `G`,
the rest `ρ₀` above: the core's step cell `p.eval ◁ ((α_).inv ≫ (θ ▷ q.evalBare) ≫ (α_).hom)` with `θ ≍ (wrapIso Wl (Σ c₁ k)).inv` is the
window cell at the rest `ρ = wrapListR Wl G ++ ρ₀` (`= Wl.reverse ++ G ++ ρ₀`). Proof: the nest dissolves into the gap braids
(`wrapIso_dissolve_cell_inv`), the wrappers fold into the gap form (`wrapHomR_gapForm_heq`), the gap form opens into the standard
placement between `rotDown`/`rotUp` (`blockInterchange_castConj_gapForm`), the gap braids are braid words (`gapBraidIn_heq`,
`gapBraidOut_heq`), and Σ-std takes any braid words (`swapCellSp_ofWords_heq`). The standard layout is the case `Wl = G = []`
(`blockInterchange_inv_std_heq_bare`). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Congruences, the two-level collapse, the emitter's `hk` -/

/-- `wrapHomR` congruence under `HEq`. -/
theorem wrapHomR_heq_congr (obj : Strand m → B) (Wl : List (Strand m)) {Y Y' Y₀ Y₀' : B} (hY : Y = Y₀) (hY' : Y' = Y₀')
    {k : Y ⟶ Y'} {k₀ : Y₀ ⟶ Y₀'} (hk : HEq k k₀) : HEq (wrapHomR obj Wl k) (wrapHomR obj Wl k₀) := by
  subst hY hY'; cases eq_of_heq hk; rfl

/-- `gapBraidIn` on equal objects. -/
theorem gapBraidIn_congr (obj : Strand m → B) (Wl : List (Strand m)) {X Y X₀ Y₀ : B} (hX : X = X₀) (hY : Y = Y₀) :
    HEq (gapBraidIn obj Wl X Y) (gapBraidIn obj Wl X₀ Y₀) := by
  subst hX hY; rfl

/-- `gapBraidOut` on equal objects. -/
theorem gapBraidOut_congr (obj : Strand m → B) (Wl : List (Strand m)) {X' Y' X₀' Y₀' : B} (hX : X' = X₀') (hY : Y' = Y₀') :
    HEq (gapBraidOut obj Wl X' Y') (gapBraidOut obj Wl X₀' Y₀') := by
  subst hX hY; rfl

/-- Congruence for `(blockInterchange f g).inv`, with the boundaries. -/
theorem blockInterchange_inv_cell_congr {X X₀ X' X₀' Y Y₀ Y' Y₀' : B} (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀) (hY' : Y' = Y₀')
    {f : X ⟶ X'} {f₀ : X₀ ⟶ X₀'} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} (hf : HEq f f₀) (hg : HEq g g₀) :
    HEqCell (blockInterchange f g).inv (blockInterchange f₀ g₀).inv := by
  subst hX hX' hY hY'; cases eq_of_heq hf; cases eq_of_heq hg; exact HEqCell.refl _

/-- Two levels of whiskers collapsed into one left and one right whisker. -/
theorem HEqCell.collapse₂ {A₀ A₁ A₂ B₂ B₁ B₀ : B} (a : A₀ ⟶ A₁) (Gi : A₁ ⟶ A₂) {u v : A₂ ⟶ B₂} (θ : u ⟶ v) (Go : B₂ ⟶ B₁)
    (b : B₁ ⟶ B₀) : HEqCell (a ◁ ((Gi ◁ (θ ▷ Go)) ▷ b)) ((a ≫ Gi) ◁ (θ ▷ (Go ≫ b))) :=
  (HEqCell.whiskerLeft rfl HEq.rfl ((HEqCell.whisker_assoc Gi (θ ▷ Go) b).trans
    (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight_comp θ Go b).symm))).trans (HEqCell.comp_whiskerLeft a Gi _).symm

/-- **The emitter's `hk`**: a letter is its gap form under `HEq` (`Letter.eval_eq_gapForm`): `Letter.heq_gapForm lG` for the upper letter
`lG` stripped to the wrappers of the gap (`lG.lower = G`, `lG.upper = ρ₀`). -/
theorem Letter.heq_gapForm {obj : Strand m → B} {ins outs : List (Strand m)} {c : paperObj obj ins ⟶ paperObj obj outs}
    {σ τ : List (Strand m)} (l : Letter obj ins outs c σ τ) : HEq l.eval (gapForm obj l.lower c l.upper) :=
  (heq_of_eq_conj_hom _ _ (Letter.eval_eq_gapForm l)).symm

/-! ### The two boundary 1-cells of the dissolved brick against the braid words -/

/-- The dissolution's LEFT 1-cell (prefix, gap braid, casts, `rotDown`) against the braid word of Σ-std: casts and association. -/
theorem heq_prefix_assembly {A₀ A₀' A₁ A₁' A₂ A₂' A₃ A₃' A₃'' A₃''' A₄ A₄' : B} {P : A₀ ⟶ A₁} {P' : A₀' ⟶ A₁'} (hA₀ : A₀ = A₀')
    (hA₁ : A₁ = A₁') (hP : HEq P P') (hA : A₁ = A₂) (e₀ : A₁' = A₂') {gIn : A₂ ⟶ A₃} {gWIn : A₂' ⟶ A₃'} (hA₂ : A₂ = A₂') (hA₃ : A₃ = A₃')
    (hg : HEq gIn gWIn) (hs₀ : A₃ = A₃'') (e₁ : A₃' = A₃''') (e₂ : A₃''' = A₃'') (Gi : A₃'' ⟶ A₄) (e₃ : A₄ = A₄') :
    HEq (((P ≫ eqToHom hA) ≫ (gIn ≫ eqToHom hs₀)) ≫ Gi)
      (P' ≫ (eqToHom e₀ ≫ (gWIn ≫ (eqToHom e₁ ≫ (eqToHom e₂ ≫ (Gi ≫ eqToHom e₃)))))) := by
  subst hA₀ hA₁ hA hA₂ hA₃ hs₀ e₁ e₃
  cases eq_of_heq hP; cases eq_of_heq hg
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc, heq_eq_eq]

/-- The dissolution's RIGHT 1-cell (`rotUp`, casts, gap braid, suffix) against the braid word of Σ-std. -/
theorem heq_suffix_assembly {B₀ B₀' B₁ B₁' B₂ B₂' B₃ B₃' B₃'' B₃''' B₄ B₄' : B} (e₃ : B₄' = B₄) (Go : B₄ ⟶ B₃'') (e₂ : B₃'' = B₃''')
    (e₁ : B₃''' = B₃') (ht₀ : B₃'' = B₃) {gOut : B₃ ⟶ B₂} {gWOut : B₃' ⟶ B₂'} (hB₃ : B₃ = B₃') (hB₂ : B₂ = B₂') (hg : HEq gOut gWOut)
    (hB : B₂ = B₁) (e₀ : B₂' = B₁') {Q : B₁ ⟶ B₀} {Q' : B₁' ⟶ B₀'} (hB₁ : B₁ = B₁') (hB₀ : B₀ = B₀') (hQ : HEq Q Q') :
    HEq (Go ≫ (eqToHom ht₀ ≫ (gOut ≫ (eqToHom hB ≫ Q))))
      (((eqToHom e₃ ≫ (Go ≫ eqToHom e₂)) ≫ (eqToHom e₁ ≫ (gWOut ≫ eqToHom e₀))) ≫ Q') := by
  subst e₃ ht₀ hB₃ e₂ hB₂ hB hB₁ hB₀
  cases eq_of_heq hg; cases eq_of_heq hQ
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc, heq_eq_eq]

/-! ### The blockInterchange kind, general layout, `.inv` -/

/-- **blockInterchange, GENERAL layout, `.inv`** (the lower letter first in the route-source word). The pair sits under the common wrapper
nest `Wl` (bottom first), the lower letter is the box `c₁` on the strand `x`, the upper letter `k` acts under the gap `G` with the rest `ρ₀`
above (`k ≍ gapForm G (pcell e₂) ρ₀`: `hk := Letter.heq_gapForm lG` for the upper letter stripped to the gap's wrappers); the source word
is `Wl ++ [x] ++ (G ++ ins₂ ++ ρ₀)` (`hs`, by `rfl`), the target word its mirror (`ht`). The window's rest is `ρ = wrapListR Wl G ++ ρ₀`
(`hρ`, by `rfl`; `= Wl.reverse ++ G ++ ρ₀`): the nest's strands join the gap in reverse order. The core's brick `θ` is compared with the
kit's nest brick by `HEqCell` (`hθ := HEqCell.refl _` at the use site: the core's `tlComp₂₂` layers ARE `wrapIso`), so no object cast enters
the statement and the words `α`, `ω` stay the letters' own. `hc := heq_of_eq_conj_hom _ _ rfl`. The standard layout is `Wl = G = []`. -/
theorem blockInterchange_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' : Strand m}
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
    (c₁ : J.obj x ⟶ J.obj x') (k : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) ⟶ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀))
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (blockInterchange c₁ k)).inv)
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x'])
    (hc : HEq c₁ (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) := by
  subst hρ
  -- the objects: paper words against the carrier's arrangements
  have hXin : paperObj J.obj r.wordIn = tensorStrands J.obj r.wordIn := paperObj_eq_tensorStrands J.obj _
  have hXout : paperObj J.obj r.wordOut = tensorStrands J.obj r.wordOut := paperObj_eq_tensorStrands J.obj _
  have hα₀ : paperObj J.obj α = tensorStrands J.obj α := paperObj_eq_tensorStrands J.obj _
  have hω₀ : paperObj J.obj ω = tensorStrands J.obj ω := paperObj_eq_tensorStrands J.obj _
  have hx₀ : J.obj x = tensorStrands J.obj (r.inputs e₁) := by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]
  have hx₀' : J.obj x' = tensorStrands J.obj (r.outputs e₁) := by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x']
  have hY₀ : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) = tensorStrands J.obj (G ++ r.inputs e₂ ++ ρ₀) :=
    paperObj_eq_tensorStrands J.obj _
  have hY₀' : paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀) = tensorStrands J.obj (G ++ r.outputs e₂ ++ ρ₀) :=
    paperObj_eq_tensorStrands J.obj _
  have hmidL : wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.inputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hmidR : wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.outputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hYw : wrapObjR J.obj Wl (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hY₀, wrapObjR_tensorStrands, hmidL]
  have hYw' : wrapObjR J.obj Wl (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) := by
    rw [hY₀', wrapObjR_tensorStrands, hmidR]
  have hs₀ : J.obj x ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (r.inputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hx₀, hYw]
  have ht₀ : tensorStrands J.obj (r.outputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) =
      J.obj x' ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hYw']
  have hsrc : wrapObj J.obj Wl (J.obj x) ⊗ paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) =
      tensorStrands J.obj (Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObj_tensorStrands, ← tensorStrands_append]
  have hsrc' : wrapObj J.obj Wl (J.obj x') ⊗ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀) =
      tensorStrands J.obj (Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObj_tensorStrands, ← tensorStrands_append]
  have htgt : J.obj x ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (r.inputs e₁ ++ wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObjR_tensorStrands, ← tensorStrands_append]
  have htgt' : J.obj x' ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)) =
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
  have hA : paperObj J.obj α = wrapObj J.obj Wl (J.obj x) ⊗ paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) := hD.hA
  have hB : paperObj J.obj ω = wrapObj J.obj Wl (J.obj x') ⊗ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀) := hD.hB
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
  have hgIn : HEq (gapBraidIn J.obj Wl (J.obj x) (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)))
      (gapWordIn J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)) :=
    (gapBraidIn_congr J.obj Wl hx₀ hY₀).trans (gapBraidIn_heq J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀))
  have hgOut : HEq (gapBraidOut J.obj Wl (J.obj x') (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)))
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

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
