import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorRightIdNatural
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenTensorEvaluator

/-!
# `evalGenMirror` at the pair `(Q, Y' ⊗ Y)` with the evaluator `(e₁ ⊗ e₂) ⊙ L_I` — brick (G4)

rightB's `evalGen_tensor_evaluator_mirror` (the bricks (e) of `EVAL_LINK_PLAN.md`, (G4)): `evalGenMirror ((e₁ ⊗ e₂) ⊙ L_I) g`, read on to the
bottom route's tail (`υ⁻¹`, `compTensorLeftId⁻¹`, `runitUnitMerge`, `a`'s naturality at `(e₁, e₂, g)`), is the window of `(Y', Y)`
opened inside `U_Q ⊗ −`, `tensorIdCompRight e₁ − e₂`, `evalGenMirror e₂ g ; υ⁻¹` under `e₁ ⊗ −` and `compTensorRightId⁻¹`, all under
`a_{Q,Y'⊗Y,A}`.

Proof. `evalGen_comp_evaluator_shift_mirror` at `ℓ := e₁ ⊗ e₂`, `u := L_I`; the windows of `(I, I)` cancel and the merges after the shift
collapse to `unitBlockMerge (e₁ ⊗ e₂) g` (`blockUnitMerge_compTensorRightId_mirror`). Then three facts:
* (a) the modification axiom of `ρ` at `(e₁, e₂)` backwards (`rightTwoUnitor_naturality_inv_mirror`): `ρ_{Q,Y'⊗Y}⁻¹ ; R_{e₁⊗e₂}⁻¹` is `a`'s
  naturality at `(e₁, e₂, U_I)`, `whiskerNatRight e₁ (R_{e₂})` and `ρ_{I,I}⁻¹`; and the slot cell `k6Gen Q (Y'⊗Y) g` against `a`'s
  naturality at `(e₁, e₂, U_I)` and `(e₁, e₂, g)` is `tensorIdCompRight e₁ (U ⊗ g) (e₂ ⊗ U_I)` and `blockUnitMerge e₂ g` under
  `e₁ ⊗ −` (`k16Gen_assocNat_pair_mirror`: `StrongTrans.naturality_iso_comp_hom` of `a` at `(U_Q, U_{Y'⊗Y}, g) ≫ (e₁, e₂, U_I)`, the raw
  constraints identified — `assocNat_pair_raw_mirror`, `assocNat_pair_inv_mirror`, `pairSrcIso_tensorIdLeft_mirror`, `pairTgtIso_hom_eq_mirror`);
* (b) the unit tail at `(I, I)`: `ρ_{I,I}⁻¹ ▷ L_I ; R_{L_I}⁻¹ ; υ⁻¹ ; runitUnitMerge = (U_I ⊗ υ⁻¹) ▷ L_I` under `a_{I,I,I}`
  (`rightTwoUnitor_runitNat_lunit_unitorsAgree_mirror`): `R` at `R_I` is `μ_{I,I} ; a ◁ (U_I ⊗ υ) ; ρ_{I,I}⁻¹` whiskered by `R_I`
  (`runitNat_runit_eq_middleTwoUnitor_mirror`, from G3's unit loop (L0) `leftTwoUnitor_rightTwoUnitor_loop_weak` at `r := I` and the
  definition of `υ`: `runit_whiskerLeft_unitorsAgree_mirror`, `unitorsAgreeStep₂_whiskerRight_runit_mirror`, `unitorsAgreeStep₁_lunitNat_runit_mirror`);
* (c) the right-hand side, by the naturality of `tensorIdCompRight`/`compTensorRightId` and the window pair, is
  `whiskerNatRight e₁ (R_{e₂})⁻¹` closed with `tensorIdCompRight` (`whiskerNatLeft_inv_tensorIdCompLeft_mirror`, the pseudofunctoriality of `⊗`
  in both factors).
Binders: the weakest class that has the cells. G2 hand et, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

variable {X X' Y Y' A : B} (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (g : A ⟶ unitObj B)

/-- The source constraint of `a` at `(U_X, U_Y, g) ≫ (f₁, f₂, U_I)` against `(f₁, f₂, g)`, raw. -/
def pairSrcIsoMirror : g ⊗ₘ (f₂ ⊗ₘ f₁) ≅ (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (𝟙 (unitObj B) ⊗ₘ (f₂ ⊗ₘ f₁)) :=
  ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) ((tensorFun B).map₂Iso (Iso.prod (λ_ f₂) (λ_ f₁))))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (g ≫ 𝟙 (unitObj B))) ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (f₂ ×ₘ f₁))) ≪≫
    (tensorFun B).mapComp (g ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (𝟙 (unitObj B) ×ₘ (f₂ ⊗ₘ f₁))

/-- The target constraint of `a` at `(U_X, U_Y, g) ≫ (f₁, f₂, U_I)` against `(f₁, f₂, g)`, raw. -/
def pairTgtIsoMirror : ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≅ (g ⊗ₘ f₂) ⊗ₘ f₁ :=
  (((tensorFun B).mapComp ((g ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X) ((𝟙 (unitObj B) ⊗ₘ f₂) ×ₘ f₁)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (𝟙 (unitObj B) ×ₘ f₂)).symm (Iso.refl (𝟙 X ≫ f₁)))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) (λ_ f₂))) (λ_ f₁))

/-- `a_{(f₁, f₂, g)}` as the pasting of `a_{(U_X, U_Y, g)}` (slot first) and `a_{(f₁, f₂, U_I)}` (the pair), raw constraints:
`StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells, transported along `(λ, λ, ρ)`. -/
theorem assocNat_pair_raw_mirror :
    (assocInvNat g f₂ f₁).hom =
      (pairSrcIsoMirror f₁ f₂ g).hom ▷ assocInv (unitObj B) Y' X' ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat g (𝟙 Y) (𝟙 X)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
        assocInv A Y X ◁ (pairTgtIsoMirror f₁ f₂ g).hom := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (g ×ₘ (𝟙 Y ×ₘ 𝟙 X)) (𝟙 (unitObj B) ×ₘ (f₂ ×ₘ f₁))
    ((ρ_ g).prod ((λ_ f₂).prod (λ_ f₁)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (g ×ₘ (𝟙 Y ×ₘ 𝟙 X)) (𝟙 (unitObj B) ×ₘ (f₂ ×ₘ f₁))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  simp only [pairSrcIsoMirror, pairTgtIsoMirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `assocNat_pair_raw_mirror` inverted: `a_{(U,U,g)}⁻¹` then `a_{(f₁,f₂,U_I)}⁻¹` is `a_{(f₁,f₂,g)}⁻¹` between the raw constraints. -/
theorem assocNat_pair_inv_mirror :
    (assocInvNat g (𝟙 Y) (𝟙 X)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A Y X ◁ (pairTgtIsoMirror f₁ f₂ g).hom ≫ (assocInvNat g f₂ f₁).inv ≫
        (pairSrcIsoMirror f₁ f₂ g).hom ▷ assocInv (unitObj B) Y' X' := by
  have key : (α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat g (𝟙 Y) (𝟙 X)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
      assocInv A Y X ◁ (pairTgtIsoMirror f₁ f₂ g).hom =
      (pairSrcIsoMirror f₁ f₂ g).inv ▷ assocInv (unitObj B) Y' X' ≫ (assocInvNat g f₂ f₁).hom := by
    rw [assocNat_pair_raw_mirror f₁ f₂ g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat g (𝟙 Y) (𝟙 X)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable {X X' Y Y' A : B} (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (g : A ⟶ unitObj B)

/-- The target constraint `pairTgtIsoMirror` in named cells: `tensorIdCompRight f₁ (U_Y ⊗ g) (f₂ ⊗ U_I)` then `blockUnitMerge f₂ g` under `f₁ ⊗ −`. -/
theorem pairTgtIso_hom_eq_mirror :
    (pairTgtIsoMirror f₁ f₂ g).hom =
      (tensorIdCompRight f₁ (g ⊗ₘ 𝟙 Y) (𝟙 (unitObj B) ⊗ₘ f₂)).hom ≫
        (tensorFun B).map₂ ((blockUnitMerge g f₂).hom ×ₘ 𝟙 f₁) := by
  simp only [pairTgtIsoMirror, tensorIdCompRight, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · show ((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (𝟙 (unitObj B) ×ₘ f₂)).inv ≫ (tensorFun B).map₂ ((ρ_ g).hom ×ₘ (λ_ f₂).hom) =
      𝟙 _ ≫ (((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (𝟙 (unitObj B) ×ₘ f₂)).inv ≫ (tensorFun B).map₂ ((ρ_ g).hom ×ₘ (λ_ f₂).hom))
    simp
  · show 𝟙 (𝟙 X ≫ f₁) ≫ (λ_ f₁).hom = (λ_ f₁).hom ≫ 𝟙 f₁
    simp

/-- The source constraint `pairSrcIsoMirror` with `k6Gen`'s unit constraint: `blockUnitMerge⁻¹` at `(f₁ ⊗ f₂, g)`. -/
theorem pairSrcIso_tensorIdLeft_mirror :
    (pairSrcIsoMirror f₁ f₂ g).hom ≫ (tensorIdRight g Y X).hom ▷ (𝟙 (unitObj B) ⊗ₘ (f₂ ⊗ₘ f₁)) =
      (blockUnitMerge g (f₂ ⊗ₘ f₁)).inv := by
  simp only [pairSrcIsoMirror, tensorIdRight, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (ρ_ g).inv ≫ 𝟙 (g ≫ 𝟙 (unitObj B)) ≫ 𝟙 g ▷ 𝟙 (unitObj B) = (ρ_ g).inv
    simp
  · show (tensorFun B).map₂ ((λ_ f₂).inv ×ₘ (λ_ f₁).inv) ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (f₂ ×ₘ f₁)).hom ≫
        ((tensorFun B).mapId (Y, X)).hom ▷ (f₂ ⊗ₘ f₁) = (λ_ (f₂ ⊗ₘ f₁)).inv
    have hl := (tensorFun B).map₂_left_unitor (f₂ ×ₘ f₁)
    have hl' : ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 X) (f₂ ×ₘ f₁)).hom ≫ ((tensorFun B).mapId (Y, X)).hom ▷ (f₂ ⊗ₘ f₁) =
        (tensorFun B).map₂ (λ_ (f₂ ×ₘ f₁)).hom ≫ (λ_ (f₂ ⊗ₘ f₁)).inv := by
      erw [hl]; simp
    rw [hl', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ f₂).inv ×ₘ (λ_ f₁).inv) ≫ (λ_ (f₂ ×ₘ f₁)).hom = 𝟙 (f₂ ×ₘ f₁) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]

/-- **The slot cell against the pair.** `k6Gen X Y g`, `a`'s naturality at `(f₁, f₂, U_I)` backwards under `U_{X⊗Y} ⊗ g`, the merge
`blockUnitMerge (f₁ ⊗ f₂) g` and `a`'s naturality at `(f₁, f₂, g)` compose to `tensorIdCompRight f₁ (U_Y ⊗ g) (f₂ ⊗ U_I)` and
`blockUnitMerge f₂ g` under `f₁ ⊗ −`, under `a_{X,Y,A}`: `a_{(f₁,f₂,g)}` is the pasting of `a_{(U,U,g)}` and `a_{(f₁,f₂,U_I)}`
(`assocNat_pair_inv_mirror`, `pairSrcIso_tensorIdLeft_mirror`, `pairTgtIso_hom_eq_mirror`). -/
theorem k16Gen_assocNat_pair_mirror :
    (k6Gen g Y X).hom ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).inv ≫ (α_ _ _ _).inv ≫
        (blockUnitMerge g (f₂ ⊗ₘ f₁)).hom ▷ assocInv (unitObj B) Y' X' ≫ (assocInvNat g f₂ f₁).hom =
      (α_ _ _ _).hom ≫ assocInv A Y X ◁ ((tensorIdCompRight f₁ (g ⊗ₘ 𝟙 Y) (𝟙 (unitObj B) ⊗ₘ f₂)).hom ≫
        (tensorFun B).map₂ ((blockUnitMerge g f₂).hom ×ₘ 𝟙 f₁)) := by
  rw [← pairTgtIso_hom_eq_mirror]
  calc _ = (assocInvNat g (𝟙 Y) (𝟙 X)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
          ((tensorIdRight g Y X).hom ▷ (assocInv (unitObj B) Y X ≫ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁)) ≫
            (g ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).inv) ≫ (α_ _ _ _).inv ≫
          (blockUnitMerge g (f₂ ⊗ₘ f₁)).hom ▷ assocInv (unitObj B) Y' X' ≫ (assocInvNat g f₂ f₁).hom := by
        simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = (assocInvNat g (𝟙 Y) (𝟙 X)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
          ((g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).inv ≫
            (tensorIdRight g Y X).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (f₂ ⊗ₘ f₁)) ≫ assocInv (unitObj B) Y' X')) ≫ (α_ _ _ _).inv ≫
          (blockUnitMerge g (f₂ ⊗ₘ f₁)).hom ▷ assocInv (unitObj B) Y' X' ≫ (assocInvNat g f₂ f₁).hom := by
        rw [← whisker_exchange (tensorIdRight g Y X).hom (assocInvNat (𝟙 (unitObj B)) f₂ f₁).inv]
    _ = ((assocInvNat g (𝟙 Y) (𝟙 X)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ f₂) ⊗ₘ f₁) ≫ (α_ _ _ _).hom ≫
            (g ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat (𝟙 (unitObj B)) f₂ f₁).inv ≫ (α_ _ _ _).inv) ≫
          ((tensorIdRight g Y X).hom ▷ (𝟙 (unitObj B) ⊗ₘ (f₂ ⊗ₘ f₁)) ≫ (blockUnitMerge g (f₂ ⊗ₘ f₁)).hom) ▷
            assocInv (unitObj B) Y' X' ≫ (assocInvNat g f₂ f₁).hom := by
        bicategory
    _ = _ := by
        rw [assocNat_pair_inv_mirror f₁ f₂ g]
        simp only [Category.assoc, comp_whiskerRight]
        rw [← comp_whiskerRight_assoc, pairSrcIso_tensorIdLeft_mirror, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `(whiskerNatRight f n)⁻¹` under `U_X ⊗ p`, closed with `tensorIdCompRight f p x`, is `tensorRightComp X p s`, `tensorIdCompRight f (p ⊙ s) y`,
`p ◁ n⁻¹` under `f ⊗ −` and `compTensorRightId f (p ⊙ x) s'` backwards: the pseudofunctoriality of `⊗` in both factors. -/
theorem whiskerNatLeft_inv_tensorIdCompLeft_mirror {X X' P₀ P M Z Z' : B} (f : X ⟶ X') (p : P₀ ⟶ P)
    {x : P ⟶ M} {s' : M ⟶ Z'} {s : P ⟶ Z} {y : Z ⟶ Z'} (n : x ≫ s' ≅ s ≫ y) :
    (p ⊗ₘ 𝟙 X) ◁ (whiskerNatRight n f).inv ≫ (α_ _ _ _).inv ≫ (tensorIdCompRight f p x).hom ▷ (s' ⊗ₘ 𝟙 X') =
      (α_ _ _ _).inv ≫ (tensorRightComp p s X).hom ▷ (y ⊗ₘ f) ≫ (tensorIdCompRight f (p ≫ s) y).hom ≫
        (tensorFun B).map₂ (((α_ _ _ _).hom ≫ p ◁ n.inv ≫ (α_ _ _ _).inv) ×ₘ 𝟙 f) ≫
        (compTensorRightId f (p ≫ x) s').inv := by
  -- the three-fold compositor law, solved two ways
  have L1 : (tensorFun B).map (p ×ₘ 𝟙 X) ◁ ((tensorFun B).mapComp (x ×ₘ f) (s' ×ₘ 𝟙 X')).hom ≫ (α_ _ _ _).inv ≫
      ((tensorFun B).mapComp (p ×ₘ 𝟙 X) (x ×ₘ f)).inv ▷ (tensorFun B).map (s' ×ₘ 𝟙 X') =
      ((tensorFun B).mapComp (p ×ₘ 𝟙 X) ((x ×ₘ f) ≫ (s' ×ₘ 𝟙 X'))).inv ≫ (tensorFun B).map₂ (α_ _ _ _).inv ≫
        ((tensorFun B).mapComp ((p ×ₘ 𝟙 X) ≫ (x ×ₘ f)) (s' ×ₘ 𝟙 X')).hom := by
    rw [← cancel_mono ((tensorFun B).mapComp ((p ×ₘ 𝟙 X) ≫ (x ×ₘ f)) (s' ×ₘ 𝟙 X')).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [mapComp_inv_whiskerRight_comp_mapComp_inv]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  have L2 : (α_ _ _ _).inv ≫ ((tensorFun B).mapComp (p ×ₘ 𝟙 X) (s ×ₘ 𝟙 X)).inv ▷ (tensorFun B).map (y ×ₘ f) ≫
      ((tensorFun B).mapComp ((p ×ₘ 𝟙 X) ≫ (s ×ₘ 𝟙 X)) (y ×ₘ f)).inv =
      (tensorFun B).map (p ×ₘ 𝟙 X) ◁ ((tensorFun B).mapComp (s ×ₘ 𝟙 X) (y ×ₘ f)).inv ≫
        ((tensorFun B).mapComp (p ×ₘ 𝟙 X) ((s ×ₘ 𝟙 X) ≫ (y ×ₘ f))).inv ≫ (tensorFun B).map₂ (α_ _ _ _).inv := by
    rw [mapComp_inv_whiskerRight_comp_mapComp_inv, Iso.inv_hom_id_assoc]
  simp only [whiskerNatRight, tensorIdCompRight, tensorRightComp, compTensorRightId, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% L1]
  erw [mapComp_hom_comp_map₂_whiskerRight, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc,
    Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv_assoc]
  rw [reassoc_of% L2]
  simp only [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
  rw [cancel_epi]
  erw [cancel_epi, cancel_mono]
  congr 1
  refine Prod.ext ?_ ?_
  · show p ◁ n.inv ≫ (α_ _ _ _).inv ≫ 𝟙 (p ≫ x) ▷ s' =
      (α_ _ _ _).inv ≫ 𝟙 (p ≫ s) ▷ y ≫ 𝟙 ((p ≫ s) ≫ y) ≫ ((α_ _ _ _).hom ≫ p ◁ n.inv ≫ (α_ _ _ _).inv) ≫ 𝟙 ((p ≫ x) ≫ s')
    simp
  · show 𝟙 X ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α_ _ _ _).inv ≫ (λ_ f).hom ▷ 𝟙 X' =
      (α_ _ _ _).inv ≫ (λ_ (𝟙 X)).hom ▷ f ≫ (λ_ f).hom ≫ 𝟙 f ≫ (ρ_ f).inv
    simp

end Weak

section UnitTail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `leftTwoUnitorAssocInv I I` through the steps of `υ`: `L_{I,I} = θ₂ ; μ_{I,I} ; (a ◁ θ₁)` (the definition of `unitorsAgreeStep₂`
read backwards), transported along `a•`: `a• ◁ θ₂`, `middleTwoUnitorMirror⁻¹`, `θ₁`. -/
theorem leftTwoUnitorAssocInv_unit_steps :
    (leftTwoUnitorAssocInv (unitObj B) (unitObj B)).hom =
      assocInv (unitObj B) (unitObj B) (unitObj B) ◁ unitorsAgreeStep₂.hom ≫
        (middleTwoUnitorMirror (unitObj B) (unitObj B)).inv ≫ unitorsAgreeStep₁.hom := by
  have hLT : (leftTwoUnitor (unitObj B) (unitObj B)).hom =
      unitorsAgreeStep₂.hom ≫ (middleTwoUnitor (unitObj B) (unitObj B)).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁ unitorsAgreeStep₁.hom := by
    rw [← cancel_epi (unitorsAgreeStep₂ (B := B)).inv, Iso.inv_hom_id_assoc, unitorsAgreeStep₂_inv]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [leftTwoUnitorAssocInv, middleTwoUnitorMirror, varTgtFirst, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [hLT]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- **The unit tail at `(I, I)`.** On `a_{I,I,I} ⊙ (U_I ⊗ R_I) ⊙ L_I`: `ρ_{I,I}⁻¹ ▷ L_I`, the naturality of `R` at `L_I` backwards,
`υ⁻¹` on the last strand and `runitUnitMerge` (`(υ ⊗ U_I) ▷ L_I ; μ_{I,I} ▷ L_I`) compose to `(U_I ⊗ υ⁻¹) ▷ L_I` under `a_{I,I,I}`:
`R` at `R_I` is `μ_{I,I}`, `U_I ⊗ υ`, `ρ_{I,I}⁻¹` (`runitNat_runit_eq_middleTwoUnitor_mirror`), and `R` at `L_I` is `R` at `R_I` transported
along `υ` (`DualPair.lunitNat_natural`). -/
theorem rightTwoUnitor_runitNat_lunit_unitorsAgree_mirror :
    (leftTwoUnitorAssocInv (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (lunitNat (runit (unitObj B))).inv ≫
        (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom ≫ runitUnitMerge.hom =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) (unitObj B) (unitObj B) ◁
        ((tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B)) := by
  have hc : (tensorFun B).map₂ ((𝟙 (𝟙 (unitObj B)) ×ₘ (unitorsAgreeIso (B := B)).hom :
        (𝟙 (unitObj B) ×ₘ lunit (unitObj B)) ⟶ (𝟙 (unitObj B) ×ₘ runit (unitObj B)))) ▷ runit (unitObj B) ≫
      (tensorFun B).map₂ ((𝟙 (𝟙 (unitObj B)) ×ₘ (unitorsAgreeIso (B := B)).inv :
        (𝟙 (unitObj B) ×ₘ runit (unitObj B)) ⟶ (𝟙 (unitObj B) ×ₘ lunit (unitObj B)))) ▷ runit (unitObj B) = 𝟙 _ := by
    have h := hom_inv_whiskerRight ((tensorFun B).map₂Iso ((Iso.prod (Iso.refl (𝟙 (unitObj B))) (unitorsAgreeIso (B := B)) :
        (𝟙 (unitObj B) ×ₘ lunit (unitObj B)) ≅ (𝟙 (unitObj B) ×ₘ runit (unitObj B))))) (runit (unitObj B))
    simpa only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv] using h
  rw [leftTwoUnitorAssocInv_unit_steps]
  simp only [runitUnitMerge, bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (unitorsAgreeStep₁_lunitNat_runit (B := B)), reassoc_of% hc, inv_hom_whiskerRight_assoc,
    ← unitorsAgreeStep₂_whiskerRight_runit]
  bicategory

end UnitTail

section Main

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(G4)** — `evalGenMirror` at the tensor pair `(Q, Y' ⊗ Y)` with the evaluator `(e₁ ⊗ e₂) ⊙ L_I` (`e₁ : Q ⟶ I`, `e₂ : Y' ⊗ Y ⟶ I`), slot
`g : A ⟶ I`, read on to the bottom route's tail (`υ⁻¹`, `compTensorLeftId⁻¹`, `runitUnitMerge`, `assocInvNat e₁ e₂ g` — the pieces of
`evalTail`), equals: the slot block of `(Y' ⊗ Y)` opened to its window inside `U_Q ⊗ (−)` (`evalWindowMirror Y' Y g`), `tensorIdCompRight`
(`(U_Q ⊗ W) ⊙ (e₁ ⊗ e₂) = e₁ ⊗ (W ⊙ e₂)`), `e₁ ⊗ (evalGenMirror e₂ g ; υ⁻¹)` — the `(Y', Y)`-evaluation of `g` inside `e₁ ⊗ (−)` —, and
`compTensorRightId⁻¹`. Both sides: `a_{Q,Y'⊗Y,A} ⊙ (U_Q ⊗ (U_{Y'⊗Y} ⊗ g)) ⊙ (U_Q ⊗ R_{Y'⊗Y}) ⊙ (e₁ ⊗ e₂) ⊙ L_I ⟶ a ⊙ (e₁ ⊗ (e₂ ⊗ g)) ⊙ (U_I ⊗ L_I) ⊙ L_I`.
Proof: unfold `evalGenMirror ((e₁ ⊗ e₂) ⊙ L_I) g` and `evalGenMirror e₂ g`; `k6Gen Q (Y' ⊗ Y) g` against `k6Gen Y' Y g` under `e₁ ⊗ (−)`: `assocInvNat`'s
pseudonaturality `assocInvNat (𝟙 Q) (𝟙 (Y'⊗Y)) g ; assocInvNat e₁ e₂ (𝟙 I)` vs `assocInvNat e₁ e₂ g` (`assocNat_comp`/`assocNat_natural₁₂`) with
`tensorIdRight`; `leftTwoUnitorAssocInv Q (Y' ⊗ Y)` against `leftTwoUnitorAssocInv Y' Y` and `lunitNat (e₁ ⊗ e₂)`: `rightTwoUnitor_naturality (e₁, e₂)` (the
axiom `ρ` natural: `leftTwoUnitorAssocInvSrcNat = leftTwoUnitorAssocInvTgtNat` through `ρ`) — this is where the pair `(Q, Y'Y)` meets `(I, I)`;
`lunitNat ((e₁ ⊗ e₂) ⊙ L_I)` by `UnitNatComp`, `blockUnitMerge ((e₁ ⊗ e₂) ⊙ L_I) g` by `UnitBlockMergeComp`; the unit tail at `I`:
`lunitNat L_I`, `leftTwoUnitorAssocInv I I`, `υ` and `runitUnitMerge` (its definition is `υ ⊗ U` and Stay's `μ`-form at `I`) — the triangle `ρ_I`–`λ_I`
coherence at `(I, I)`. -/
theorem evalGen_tensor_evaluator_mirror {Q Y' Y A : B} (e₁ : Q ⟶ unitObj B) (e₂ : Y ⊗ Y' ⟶ unitObj B) (g : A ⟶ unitObj B) :
    (evalGenMirror ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) g ⊗≫
      (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫
      (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫
      (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫
      (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ :
      assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ 𝟙 (Y ⊗ Y')) ⊗ₘ 𝟙 Q) ≫ (lunit (Y ⊗ Y') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B) ⟶
        assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ e₂) ⊗ₘ e₁) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) =
    𝟙 _ ⊗≫
      assocInv A (Y ⊗ Y') Q ◁ (((tensorRightComp (g ⊗ₘ 𝟙 (Y ⊗ Y')) (lunit (Y ⊗ Y')) Q).hom ≫
          (tensorFun B).map₂ ((evalWindowMirror Y' Y g).hom ×ₘ 𝟙 (𝟙 Q))) ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ⊗≫
      assocInv A (Y ⊗ Y') Q ◁
        ((tensorIdCompRight e₁ (assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) e₂).hom ▷ runit (unitObj B)) ⊗≫
      assocInv A (Y ⊗ Y') Q ◁ (((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A Y Y' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 e₁) :
          ((assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) ≫ e₂) ⊗ₘ 
          e₁ ⟶
            ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
            e₁) ▷ runit (unitObj B)) ⊗≫
      assocInv A (Y ⊗ Y') Q ◁ (((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 e₁) :
          ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
          e₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ e₁) ▷ runit (unitObj B)) ⊗≫
      assocInv A (Y ⊗ Y') Q ◁ ((compTensorRightId e₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
  -- the window pair inside `e₁ ⊗ −`: `evalWindowMirror Y' Y g` opened and closed again by `evalGenMirror e₂ g`
  have hW : (evalWindowMirror Y' Y g).hom ▷ e₂ ≫ (α_ _ _ _).hom ≫ assocInv A Y Y' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g =
      (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (Y ⊗ Y')) ◁ (lunitNat e₂).inv ≫ (α_ _ _ _).inv ≫
        (blockUnitMerge g e₂).hom ▷ lunit (unitObj B) := by
    rw [evalGen_eq_evalWindow_mirror]
    calc _ = 𝟙 _ ⊗≫ ((evalWindowMirror Y' Y g).hom ≫ (evalWindowMirror Y' Y g).inv) ▷ e₂ ⊗≫
            (g ⊗ₘ 𝟙 (Y ⊗ Y')) ◁ (lunitNat e₂).inv ⊗≫ (blockUnitMerge g e₂).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, id_whiskerRight]
          bicategory
  -- the right-hand side's content under `a_{Q,Y'⊗Y,A} ◁ (− ▷ L_I)`, reduced to `whiskerNatLeft_inv_tensorIdCompLeft_mirror`
  have hΦ : (α_ _ _ _).inv ≫
      (tensorRightComp (g ⊗ₘ 𝟙 (Y ⊗ Y')) (lunit (Y ⊗ Y')) Q).hom ▷ (e₂ ⊗ₘ e₁) ≫
      (tensorFun B).map₂ ((evalWindowMirror Y' Y g).hom ×ₘ 𝟙 (𝟙 Q)) ▷ (e₂ ⊗ₘ e₁) ≫
      (tensorIdCompRight e₁ (assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) e₂).hom ≫
      ((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A Y Y' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 e₁) :
        ((assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) ≫ e₂) ⊗ₘ 
        e₁ ⟶
          ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
          e₁) ≫
      ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 e₁) :
        ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
        e₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ e₁) ≫
      (compTensorRightId e₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv =
      ((g ⊗ₘ 𝟙 (Y ⊗ Y')) ⊗ₘ 𝟙 Q) ◁ (whiskerNatRight (lunitNat e₂) e₁).inv ≫ (α_ _ _ _).inv ≫
      ((tensorIdCompRight e₁ (g ⊗ₘ 𝟙 (Y ⊗ Y')) (𝟙 (unitObj B) ⊗ₘ e₂)).hom ≫
        (tensorFun B).map₂ ((blockUnitMerge g e₂).hom ×ₘ 𝟙 e₁)) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
      ((g ⊗ₘ e₂) ⊗ₘ e₁) ◁ (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) := by
    have hinner : (((evalWindowMirror Y' Y g).hom ▷ e₂) ×ₘ 𝟙 e₁) ≫
        (((α_ _ _ _).hom ≫ assocInv A Y Y' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 e₁) =
        (((α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (Y ⊗ Y')) ◁ (lunitNat e₂).inv ≫ (α_ _ _ _).inv) ×ₘ 𝟙 e₁) ≫
          (((blockUnitMerge g e₂).hom ▷ lunit (unitObj B)) ×ₘ 𝟙 e₁) := by
      refine Prod.ext ?_ ?_
      · show (evalWindowMirror Y' Y g).hom ▷ e₂ ≫ (α_ _ _ _).hom ≫ assocInv A Y Y' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g =
          ((α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (Y ⊗ Y')) ◁ (lunitNat e₂).inv ≫ (α_ _ _ _).inv) ≫
            (blockUnitMerge g e₂).hom ▷ lunit (unitObj B)
        rw [hW]
        simp only [Category.assoc]
      · show 𝟙 e₁ ≫ 𝟙 e₁ = 𝟙 e₁ ≫ 𝟙 e₁
        rfl
    rw [tensorIdCompRight_natural_left_assoc, compTensorRightId_inv_natural, ← PrelaxFunctor.map₂_comp_assoc, hinner,
      PrelaxFunctor.map₂_comp_assoc, compTensorRightId_inv_natural_left_assoc,
      ← reassoc_of% (whiskerNatLeft_inv_tensorIdCompLeft_mirror e₁ (g ⊗ₘ 𝟙 (Y ⊗ Y')) (lunitNat e₂))]
    simp only [comp_whiskerRight, Category.assoc]
  -- the modification axiom of `ρ` at `(e₁, e₂)`, read backwards
  have hρ : (leftTwoUnitorAssocInv (Y ⊗ Y') Q).hom ▷ (e₂ ⊗ₘ e₁) ≫ (lunitNat (e₂ ⊗ₘ e₁)).inv =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) (Y ⊗ Y') Q ◁ (whiskerNatRight (lunitNat e₂) e₁).inv ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 (unitObj B)) e₂ e₁).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (leftTwoUnitorAssocInv (unitObj B) (unitObj B)).hom := by
    have h0 := rightTwoUnitor_naturality_inv_mirror e₁ e₂
    rw [rightTwoUnitorTgtNat_inv_eq_mirror] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  -- the merges after the shift: `blockUnitMerge L_I g`, `tensorIdCompLeft`, `compTensorLeftId⁻¹` against `υ⁻¹` collapse to `unitBlockMerge`
  have hbI : (blockInterchange g (e₂ ⊗ₘ e₁)).inv ≫ (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom = (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom := by
    simp [blockInterchange]
  have hM : 𝟙 ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ ((g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫
          lunit (unitObj B)) ⊗≫
        (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ ((blockUnitMerge g (runit (unitObj B))).hom ▷ lunit (unitObj B)) ⊗≫
        (tensorIdCompLeft g (e₂ ⊗ₘ e₁) (runit (unitObj B))).hom ▷ lunit (unitObj B) ⊗≫
        (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫
        (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫
        𝟙 ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) =
      𝟙 ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ ((g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫
          lunit (unitObj B)) ⊗≫
        (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (((g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ◁
          unitorsAgreeIso.hom) ⊗≫
        (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫
        𝟙 ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) := by
    have h1 := blockUnitMerge_compTensorRightId_mirror (e₂ ⊗ₘ e₁) (runit (unitObj B)) g
    have h2 : (tensorIdCompLeft g (e₂ ⊗ₘ e₁) (runit (unitObj B))).hom ≫
        (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv =
        (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (blockUnitMerge g (runit (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
          (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h1, whiskerLeft_inv_hom_assoc]
    calc _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ ((blockUnitMerge g (runit (unitObj B))).hom ▷ lunit (unitObj B)) ⊗≫
            ((tensorIdCompLeft g (e₂ ⊗ₘ e₁) (runit (unitObj B))).hom ▷ lunit (unitObj B) ≫
              (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom) ⊗≫
            (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ ((blockUnitMerge g (runit (unitObj B))).hom ▷ lunit (unitObj B)) ⊗≫
            ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (g ⊗ₘ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫
            ((tensorIdCompLeft g (e₂ ⊗ₘ e₁) (runit (unitObj B))).hom ≫
              (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv) ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (tensorIdCompLeft g (e₂ ⊗ₘ e₁) (runit (unitObj B))).hom unitorsAgreeIso.hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ ((blockUnitMerge g (runit (unitObj B))).hom ▷ lunit (unitObj B)) ⊗≫
            (((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (g ⊗ₘ runit (unitObj B))) ◁ unitorsAgreeIso.hom ≫
              ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (blockUnitMerge g (runit (unitObj B))).inv) ▷ runit (unitObj B)) ⊗≫
            (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
          rw [h2]
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁
              (((blockUnitMerge g (runit (unitObj B))).hom ≫ (blockUnitMerge g (runit (unitObj B))).inv) ▷
                lunit (unitObj B)) ⊗≫
            (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (((g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ◁
              unitorsAgreeIso.hom) ⊗≫
            (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (blockUnitMerge g (runit (unitObj B))).inv) unitorsAgreeIso.hom]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          bicategory
  have hK := k16Gen_assocNat_pair_mirror e₁ e₂ g
  have hU := rightTwoUnitor_runitNat_lunit_unitorsAgree_mirror (B := B)
  rw [evalGen_comp_evaluator_shift_mirror (e₂ ⊗ₘ e₁) (runit (unitObj B)) g, shiftCellMirror, evalGen_eq_evalWindow_mirror (runit (unitObj B)) g]
  calc _ = 𝟙 _ ⊗≫ (evalWindowMirror Q (Y ⊗ Y') g).inv ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁ ((lunitNat (e₂ ⊗ₘ e₁)).inv ▷ runit (unitObj B)) ⊗≫
          (blockInterchange g (e₂ ⊗ₘ e₁)).inv ▷ (lunit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B)) ⊗≫
          (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ (((evalWindowMirror (unitObj B) (unitObj B) g).hom ≫ (evalWindowMirror (unitObj B) (unitObj B) g).inv) ▷
            runit (unitObj B)) ⊗≫
          (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ ((g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ◁ (lunitNat (runit (unitObj B))).inv) ⊗≫
          (𝟙 ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ ((g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫
              lunit (unitObj B)) ⊗≫
            (𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ ((blockUnitMerge g (runit (unitObj B))).hom ▷ lunit (unitObj B)) ⊗≫
            (tensorIdCompLeft g (e₂ ⊗ₘ e₁) (runit (unitObj B))).hom ▷ lunit (unitObj B) ⊗≫
            (g ⊗ₘ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫
            (compTensorLeftId g (e₂ ⊗ₘ e₁) (runit (unitObj B))).inv ▷ runit (unitObj B) ⊗≫
            𝟙 ((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror Q (Y ⊗ Y') g).inv ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁ ((lunitNat (e₂ ⊗ₘ e₁)).inv ▷ runit (unitObj B)) ⊗≫
          ((blockInterchange g (e₂ ⊗ₘ e₁)).inv ▷ (lunit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B)) ≫
            ((𝟙 A ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ (g ⊗ₘ 𝟙 (unitObj B ⊗ unitObj B))) ◁
              ((lunitNat (runit (unitObj B))).inv ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom) ≫
            (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ runit (unitObj B))) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hM, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindowMirror Q (Y ⊗ Y') g).inv ▷ ((e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁ ((lunitNat (e₂ ⊗ₘ e₁)).inv ▷ runit (unitObj B)) ⊗≫
          (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷ (lunit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁
            ((lunitNat (runit (unitObj B))).inv ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (unitBlockMerge g (e₂ ⊗ₘ e₁)).hom
          ((lunitNat (runit (unitObj B))).inv ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom),
          ← comp_whiskerRight_assoc, hbI]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g (Y ⊗ Y') Q).hom ▷ ((lunit (Y ⊗ Y') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            (((leftTwoUnitorAssocInv (Y ⊗ Y') Q).hom ▷ (e₂ ⊗ₘ e₁) ≫ (lunitNat (e₂ ⊗ₘ e₁)).inv) ▷ runit (unitObj B)) ⊗≫
          (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷ (lunit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁
            ((lunitNat (runit (unitObj B))).inv ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [evalWindow_inv_mirror]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g (Y ⊗ Y') Q).hom ▷ ((lunit (Y ⊗ Y') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            ((assocInv (unitObj B) (Y ⊗ Y') Q ◁ (whiskerNatRight (lunitNat e₂) e₁).inv) ▷ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            (((assocInvNat (𝟙 (unitObj B)) e₂ e₁).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫
          (((g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ≫ (𝟙 (unitObj B) ⊗ₘ (e₂ ⊗ₘ e₁))) ◁
              ((leftTwoUnitorAssocInv (unitObj B) (unitObj B)).hom ▷ runit (unitObj B)) ≫
            (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷ (lunit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B))) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁
            ((lunitNat (runit (unitObj B))).inv ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁ runitUnitMerge.hom ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hρ]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g (Y ⊗ Y') Q).hom ▷ ((lunit (Y ⊗ Y') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            ((assocInv (unitObj B) (Y ⊗ Y') Q ◁ (whiskerNatRight (lunitNat e₂) e₁).inv) ▷ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            (((assocInvNat (𝟙 (unitObj B)) e₂ e₁).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫
          (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷
            ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ (e₂ ⊗ₘ e₁)) ◁
            ((leftTwoUnitorAssocInv (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (lunitNat (runit (unitObj B))).inv ≫
              (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom ≫ runitUnitMerge.hom) ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom
          ((leftTwoUnitorAssocInv (unitObj B) (unitObj B)).hom ▷ runit (unitObj B))]
        bicategory
    _ = 𝟙 _ ⊗≫ (k6Gen g (Y ⊗ Y') Q).hom ▷ ((lunit (Y ⊗ Y') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁) ≫ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            ((assocInv (unitObj B) (Y ⊗ Y') Q ◁ (whiskerNatRight (lunitNat e₂) e₁).inv) ▷ runit (unitObj B)) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            (((assocInvNat (𝟙 (unitObj B)) e₂ e₁).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫
          (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷
            ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ⊗≫
          (((g ⊗ₘ (e₂ ⊗ₘ e₁)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ◁
              ((tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B)) ≫
            (assocInvNat g e₂ e₁).hom ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [hU]
        bicategory
    _ = 𝟙 _ ⊗≫ ((k6Gen g (Y ⊗ Y') Q).hom ▷ (((lunit (Y ⊗ Y') ⊗ₘ 𝟙 Q) ≫ (e₂ ⊗ₘ e₁)) ≫ runit (unitObj B)) ≫
            ((g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ≫ assocInv (unitObj B) (Y ⊗ Y') Q) ◁
              ((whiskerNatRight (lunitNat e₂) e₁).inv ▷ runit (unitObj B))) ⊗≫
          (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁
            (((assocInvNat (𝟙 (unitObj B)) e₂ e₁).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫
          (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷
            ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) ⊗≫
          (assocInvNat g e₂ e₁).hom ▷ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫
          (assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ e₂) ⊗ₘ e₁)) ◁
            ((tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocInvNat g e₂ e₁).hom
          ((tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B))]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ 𝟙 (Y ⊗ Y')) ⊗ₘ 𝟙 Q)) ◁
            ((whiskerNatRight (lunitNat e₂) e₁).inv ▷ runit (unitObj B)) ⊗≫
          ((k6Gen g (Y ⊗ Y') Q).hom ▷ ((𝟙 (unitObj B) ⊗ₘ e₂) ⊗ₘ e₁) ≫ (α_ _ _ _).hom ≫
            (g ⊗ₘ 𝟙 ((Y ⊗ Y') ⊗ Q)) ◁ (assocInvNat (𝟙 (unitObj B)) e₂ e₁).inv ≫ (α_ _ _ _).inv ≫
            (blockUnitMerge g (e₂ ⊗ₘ e₁)).hom ▷ assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (assocInvNat g e₂ e₁).hom) ▷
            ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫
          (assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ e₂) ⊗ₘ e₁)) ◁
            ((tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k6Gen g (Y ⊗ Y') Q).hom ((whiskerNatRight (lunitNat e₂) e₁).inv ▷ runit (unitObj B))]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ 𝟙 (Y ⊗ Y')) ⊗ₘ 𝟙 Q)) ◁
            ((whiskerNatRight (lunitNat e₂) e₁).inv ▷ runit (unitObj B)) ⊗≫
          ((α_ _ _ _).hom ≫ assocInv A (Y ⊗ Y') Q ◁
            ((tensorIdCompRight e₁ (g ⊗ₘ 𝟙 (Y ⊗ Y')) (𝟙 (unitObj B) ⊗ₘ e₂)).hom ≫
              (tensorFun B).map₂ ((blockUnitMerge g e₂).hom ×ₘ 𝟙 e₁))) ▷
            ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ⊗≫
          (assocInv A (Y ⊗ Y') Q ≫ ((g ⊗ₘ e₂) ⊗ₘ e₁)) ◁
            ((tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ assocInv A (Y ⊗ Y') Q ◁
          ((((g ⊗ₘ 𝟙 (Y ⊗ Y')) ⊗ₘ 𝟙 Q) ◁ (whiskerNatRight (lunitNat e₂) e₁).inv ≫ (α_ _ _ _).inv ≫
            ((tensorIdCompRight e₁ (g ⊗ₘ 𝟙 (Y ⊗ Y')) (𝟙 (unitObj B) ⊗ₘ e₂)).hom ≫
              (tensorFun B).map₂ ((blockUnitMerge g e₂).hom ×ₘ 𝟙 e₁)) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((g ⊗ₘ e₂) ⊗ₘ e₁) ◁ (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B)))) ▷ runit (unitObj B)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv A (Y ⊗ Y') Q ◁
          (((α_ _ _ _).inv ≫
            (tensorRightComp (g ⊗ₘ 𝟙 (Y ⊗ Y')) (lunit (Y ⊗ Y')) Q).hom ▷ (e₂ ⊗ₘ e₁) ≫
            (tensorFun B).map₂ ((evalWindowMirror Y' Y g).hom ×ₘ 𝟙 (𝟙 Q)) ▷ (e₂ ⊗ₘ e₁) ≫
            (tensorIdCompRight e₁ (assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) e₂).hom ≫
            ((tensorFun B).map₂ (((α_ _ _ _).hom ≫ assocInv A Y Y' ◁ (α_ _ _ _).hom ≫ evalGenMirror e₂ g) ×ₘ 𝟙 e₁) :
              ((assocInv A Y Y' ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Y') ≫ (lunit Y ⊗ₘ 𝟙 Y')) ≫ e₂) ⊗ₘ 
              e₁ ⟶
                ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
                e₁) ≫
            ((tensorFun B).map₂ (((g ⊗ₘ e₂) ◁ unitorsAgreeIso.hom) ×ₘ 𝟙 e₁) :
              ((g ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ 
              e₁ ⟶ ((g ⊗ₘ e₂) ≫ runit (unitObj B)) ⊗ₘ e₁) ≫
            (compTensorRightId e₁ (g ⊗ₘ e₂) (runit (unitObj B))).inv) ▷ runit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hΦ]
    _ = _ := by
        bicategory

end Main

end Cattrace.MonoidalBicategory
