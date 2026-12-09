import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.CompTensorLeftIdNatural
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# `evalGen` at the pair `(Q, Y' ⊗ Y)` with the evaluator `(e₁ ⊗ e₂) ⊙ L_I` — brick (G4)

rightB's `evalGen_tensor_evaluator` (the bricks (e) of `EVAL_LINK_PLAN.md`, (G4)): `evalGen ((e₁ ⊗ e₂) ⊙ L_I) g`, read on to the
bottom route's tail (`υ⁻¹`, `compTensorRightId⁻¹`, `lunitUnitMerge`, `a`'s naturality at `(e₁, e₂, g)`), is the window of `(Y', Y)`
opened inside `U_Q ⊗ −`, `tensorIdCompLeft e₁ − e₂`, `evalGen e₂ g ; υ⁻¹` under `e₁ ⊗ −` and `compTensorLeftId⁻¹`, all under
`a_{Q,Y'⊗Y,A}`.

Proof. `evalGen_comp_evaluator_shift` at `ℓ := e₁ ⊗ e₂`, `u := L_I`; the windows of `(I, I)` cancel and the merges after the shift
collapse to `blockUnitMerge (e₁ ⊗ e₂) g` (`blockUnitMerge_compTensorRightId`). Then three facts:
* (a) the modification axiom of `ρ` at `(e₁, e₂)` backwards (`rightTwoUnitor_naturality_inv`): `ρ_{Q,Y'⊗Y}⁻¹ ; R_{e₁⊗e₂}⁻¹` is `a`'s
  naturality at `(e₁, e₂, U_I)`, `whiskerNatLeft e₁ (R_{e₂})` and `ρ_{I,I}⁻¹`; and the slot cell `k16Gen Q (Y'⊗Y) g` against `a`'s
  naturality at `(e₁, e₂, U_I)` and `(e₁, e₂, g)` is `tensorIdCompLeft e₁ (U ⊗ g) (e₂ ⊗ U_I)` and `unitBlockMerge e₂ g` under
  `e₁ ⊗ −` (`k16Gen_assocNat_pair`: `StrongTrans.naturality_iso_comp_hom` of `a` at `(U_Q, U_{Y'⊗Y}, g) ≫ (e₁, e₂, U_I)`, the raw
  constraints identified — `assocNat_pair_raw`, `assocNat_pair_inv`, `pairSrcIso_tensorIdLeft`, `pairTgtIso_hom_eq`);
* (b) the unit tail at `(I, I)`: `ρ_{I,I}⁻¹ ▷ L_I ; R_{L_I}⁻¹ ; υ⁻¹ ; lunitUnitMerge = (U_I ⊗ υ⁻¹) ▷ L_I` under `a_{I,I,I}`
  (`rightTwoUnitor_runitNat_lunit_unitorsAgree`): `R` at `R_I` is `μ_{I,I} ; a ◁ (U_I ⊗ υ) ; ρ_{I,I}⁻¹` whiskered by `R_I`
  (`runitNat_runit_eq_middleTwoUnitor`, from G3's unit loop (L0) `leftTwoUnitor_rightTwoUnitor_loop` (SlotUnitForms.UnitLoop, weak-bound since the in-place set of 2026-11-15) at `r := I` and the
  definition of `υ`: `runit_whiskerLeft_unitorsAgree`, `unitorsAgreeStep₂_whiskerRight_runit`, `unitorsAgreeStep₁_lunitNat_runit`);
* (c) the right-hand side, by the naturality of `tensorIdCompLeft`/`compTensorLeftId` and the window pair, is
  `whiskerNatLeft e₁ (R_{e₂})⁻¹` closed with `tensorIdCompLeft` (`whiskerNatLeft_inv_tensorIdCompLeft`, the pseudofunctoriality of `⊗`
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
def pairSrcIso : (f₁ ⊗ₘ f₂) ⊗ₘ g ≅ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ 𝟙 (unitObj B)) :=
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ f₁) (λ_ f₂))) (ρ_ g))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (f₁ ×ₘ f₂)) (Iso.refl (g ≫ 𝟙 (unitObj B)))) ≪≫
    (tensorFun B).mapComp ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ g) ((f₁ ⊗ₘ f₂) ×ₘ 𝟙 (unitObj B))

/-- The target constraint of `a` at `(U_X, U_Y, g) ≫ (f₁, f₂, U_I)` against `(f₁, f₂, g)`, raw. -/
def pairTgtIso : (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≅ f₁ ⊗ₘ (f₂ ⊗ₘ g) :=
  (((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 Y ⊗ₘ g)) (f₁ ×ₘ (f₂ ⊗ₘ 𝟙 (unitObj B)))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ f₁)) ((tensorFun B).mapComp (𝟙 Y ×ₘ g) (f₂ ×ₘ 𝟙 (unitObj B))).symm)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ f₁) ((tensorFun B).map₂Iso (Iso.prod (λ_ f₂) (ρ_ g))))

/-- `a_{(f₁, f₂, g)}` as the pasting of `a_{(U_X, U_Y, g)}` (slot first) and `a_{(f₁, f₂, U_I)}` (the pair), raw constraints:
`StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells, transported along `(λ, λ, ρ)`. -/
theorem assocNat_pair_raw :
    (assocNat f₁ f₂ g).hom =
      (pairSrcIso f₁ f₂ g).hom ▷ assoc X' Y' (unitObj B) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 X) (𝟙 Y) g).hom ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        assoc X Y A ◁ (pairTgtIso f₁ f₂ g).hom := by
  have h := (assocEquiv B).hom.naturality_iso_comp_hom (𝟙 X ×ₘ (𝟙 Y ×ₘ g)) (f₁ ×ₘ (f₂ ×ₘ 𝟙 (unitObj B)))
    ((λ_ f₁).prod ((λ_ f₂).prod (ρ_ g)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 X ×ₘ (𝟙 Y ×ₘ g)) (f₁ ×ₘ (f₂ ×ₘ 𝟙 (unitObj B)))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  simp only [pairSrcIso, pairTgtIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `assocNat_pair_raw` inverted: `a_{(U,U,g)}⁻¹` then `a_{(f₁,f₂,U_I)}⁻¹` is `a_{(f₁,f₂,g)}⁻¹` between the raw constraints. -/
theorem assocNat_pair_inv :
    (assocNat (𝟙 X) (𝟙 Y) g).inv ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assoc X Y A ◁ (pairTgtIso f₁ f₂ g).hom ≫ (assocNat f₁ f₂ g).inv ≫
        (pairSrcIso f₁ f₂ g).hom ▷ assoc X' Y' (unitObj B) := by
  have key : (α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 X) (𝟙 Y) g).hom ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      assoc X Y A ◁ (pairTgtIso f₁ f₂ g).hom =
      (pairSrcIso f₁ f₂ g).inv ▷ assoc X' Y' (unitObj B) ≫ (assocNat f₁ f₂ g).hom := by
    rw [assocNat_pair_raw f₁ f₂ g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫
      (assocNat (𝟙 X) (𝟙 Y) g).hom ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable {X X' Y Y' A : B} (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (g : A ⟶ unitObj B)

/-- The target constraint `pairTgtIso` in named cells: `tensorIdCompLeft f₁ (U_Y ⊗ g) (f₂ ⊗ U_I)` then `unitBlockMerge f₂ g` under `f₁ ⊗ −`. -/
theorem pairTgtIso_hom_eq :
    (pairTgtIso f₁ f₂ g).hom =
      (tensorIdCompLeft f₁ (𝟙 Y ⊗ₘ g) (f₂ ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 f₁ ×ₘ (unitBlockMerge f₂ g).hom) := by
  simp only [pairTgtIso, tensorIdCompLeft, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · show 𝟙 (𝟙 X ≫ f₁) ≫ (λ_ f₁).hom = (λ_ f₁).hom ≫ 𝟙 f₁
    simp
  · show ((tensorFun B).mapComp (𝟙 Y ×ₘ g) (f₂ ×ₘ 𝟙 (unitObj B))).inv ≫ (tensorFun B).map₂ ((λ_ f₂).hom ×ₘ (ρ_ g).hom) =
      𝟙 _ ≫ (((tensorFun B).mapComp (𝟙 Y ×ₘ g) (f₂ ×ₘ 𝟙 (unitObj B))).inv ≫ (tensorFun B).map₂ ((λ_ f₂).hom ×ₘ (ρ_ g).hom))
    simp

/-- The source constraint `pairSrcIso` with `k16Gen`'s unit constraint: `unitBlockMerge⁻¹` at `(f₁ ⊗ f₂, g)`. -/
theorem pairSrcIso_tensorIdLeft :
    (pairSrcIso f₁ f₂ g).hom ≫ (tensorIdLeft X Y g).hom ▷ ((f₁ ⊗ₘ f₂) ⊗ₘ 𝟙 (unitObj B)) =
      (unitBlockMerge (f₁ ⊗ₘ f₂) g).inv := by
  simp only [pairSrcIso, tensorIdLeft, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (tensorFun B).map₂ ((λ_ f₁).inv ×ₘ (λ_ f₂).inv) ≫ ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (f₁ ×ₘ f₂)).hom ≫
        ((tensorFun B).mapId (X, Y)).hom ▷ (f₁ ⊗ₘ f₂) = (λ_ (f₁ ⊗ₘ f₂)).inv
    have hl := (tensorFun B).map₂_left_unitor (f₁ ×ₘ f₂)
    have hl' : ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (f₁ ×ₘ f₂)).hom ≫ ((tensorFun B).mapId (X, Y)).hom ▷ (f₁ ⊗ₘ f₂) =
        (tensorFun B).map₂ (λ_ (f₁ ×ₘ f₂)).hom ≫ (λ_ (f₁ ⊗ₘ f₂)).inv := by
      erw [hl]; simp
    rw [hl', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ f₁).inv ×ₘ (λ_ f₂).inv) ≫ (λ_ (f₁ ×ₘ f₂)).hom = 𝟙 (f₁ ×ₘ f₂) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]
  · show (ρ_ g).inv ≫ 𝟙 (g ≫ 𝟙 (unitObj B)) ≫ 𝟙 g ▷ 𝟙 (unitObj B) = (ρ_ g).inv
    simp

/-- **The slot cell against the pair.** `k16Gen X Y g`, `a`'s naturality at `(f₁, f₂, U_I)` backwards under `U_{X⊗Y} ⊗ g`, the merge
`unitBlockMerge (f₁ ⊗ f₂) g` and `a`'s naturality at `(f₁, f₂, g)` compose to `tensorIdCompLeft f₁ (U_Y ⊗ g) (f₂ ⊗ U_I)` and
`unitBlockMerge f₂ g` under `f₁ ⊗ −`, under `a_{X,Y,A}`: `a_{(f₁,f₂,g)}` is the pasting of `a_{(U,U,g)}` and `a_{(f₁,f₂,U_I)}`
(`assocNat_pair_inv`, `pairSrcIso_tensorIdLeft`, `pairTgtIso_hom_eq`). -/
theorem k16Gen_assocNat_pair :
    (k16Gen X Y g).hom ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
        (𝟙 (X ⊗ Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge (f₁ ⊗ₘ f₂) g).hom ▷ assoc X' Y' (unitObj B) ≫ (assocNat f₁ f₂ g).hom =
      (α_ _ _ _).hom ≫ assoc X Y A ◁ ((tensorIdCompLeft f₁ (𝟙 Y ⊗ₘ g) (f₂ ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 f₁ ×ₘ (unitBlockMerge f₂ g).hom)) := by
  rw [← pairTgtIso_hom_eq]
  calc _ = (assocNat (𝟙 X) (𝟙 Y) g).inv ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
          ((tensorIdLeft X Y g).hom ▷ (assoc X Y (unitObj B) ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B)))) ≫
            (𝟙 (X ⊗ Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).inv) ≫ (α_ _ _ _).inv ≫
          (unitBlockMerge (f₁ ⊗ₘ f₂) g).hom ▷ assoc X' Y' (unitObj B) ≫ (assocNat f₁ f₂ g).hom := by
        simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = (assocNat (𝟙 X) (𝟙 Y) g).inv ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
          (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).inv ≫
            (tensorIdLeft X Y g).hom ▷ (((f₁ ⊗ₘ f₂) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc X' Y' (unitObj B))) ≫ (α_ _ _ _).inv ≫
          (unitBlockMerge (f₁ ⊗ₘ f₂) g).hom ▷ assoc X' Y' (unitObj B) ≫ (assocNat f₁ f₂ g).hom := by
        rw [← whisker_exchange (tensorIdLeft X Y g).hom (assocNat f₁ f₂ (𝟙 (unitObj B))).inv]
    _ = ((assocNat (𝟙 X) (𝟙 Y) g).inv ▷ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
            ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ g) ◁ (assocNat f₁ f₂ (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv) ≫
          ((tensorIdLeft X Y g).hom ▷ ((f₁ ⊗ₘ f₂) ⊗ₘ 𝟙 (unitObj B)) ≫ (unitBlockMerge (f₁ ⊗ₘ f₂) g).hom) ▷
            assoc X' Y' (unitObj B) ≫ (assocNat f₁ f₂ g).hom := by
        bicategory
    _ = _ := by
        rw [assocNat_pair_inv f₁ f₂ g]
        simp only [Category.assoc, comp_whiskerRight]
        rw [← comp_whiskerRight_assoc, pairSrcIso_tensorIdLeft, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `(whiskerNatLeft f n)⁻¹` under `U_X ⊗ p`, closed with `tensorIdCompLeft f p x`, is `tensorLeftComp X p s`, `tensorIdCompLeft f (p ⊙ s) y`,
`p ◁ n⁻¹` under `f ⊗ −` and `compTensorLeftId f (p ⊙ x) s'` backwards: the pseudofunctoriality of `⊗` in both factors. -/
theorem whiskerNatLeft_inv_tensorIdCompLeft {X X' P₀ P M Z Z' : B} (f : X ⟶ X') (p : P₀ ⟶ P)
    {x : P ⟶ M} {s' : M ⟶ Z'} {s : P ⟶ Z} {y : Z ⟶ Z'} (n : x ≫ s' ≅ s ≫ y) :
    (𝟙 X ⊗ₘ p) ◁ (whiskerNatLeft f n).inv ≫ (α_ _ _ _).inv ≫ (tensorIdCompLeft f p x).hom ▷ (𝟙 X' ⊗ₘ s') =
      (α_ _ _ _).inv ≫ (tensorLeftComp X p s).hom ▷ (f ⊗ₘ y) ≫ (tensorIdCompLeft f (p ≫ s) y).hom ≫
        (tensorFun B).map₂ (𝟙 f ×ₘ ((α_ _ _ _).hom ≫ p ◁ n.inv ≫ (α_ _ _ _).inv)) ≫
        (compTensorLeftId f (p ≫ x) s').inv := by
  -- the three-fold compositor law, solved two ways
  have L1 : (tensorFun B).map (𝟙 X ×ₘ p) ◁ ((tensorFun B).mapComp (f ×ₘ x) (𝟙 X' ×ₘ s')).hom ≫ (α_ _ _ _).inv ≫
      ((tensorFun B).mapComp (𝟙 X ×ₘ p) (f ×ₘ x)).inv ▷ (tensorFun B).map (𝟙 X' ×ₘ s') =
      ((tensorFun B).mapComp (𝟙 X ×ₘ p) ((f ×ₘ x) ≫ (𝟙 X' ×ₘ s'))).inv ≫ (tensorFun B).map₂ (α_ _ _ _).inv ≫
        ((tensorFun B).mapComp ((𝟙 X ×ₘ p) ≫ (f ×ₘ x)) (𝟙 X' ×ₘ s')).hom := by
    rw [← cancel_mono ((tensorFun B).mapComp ((𝟙 X ×ₘ p) ≫ (f ×ₘ x)) (𝟙 X' ×ₘ s')).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [mapComp_inv_whiskerRight_comp_mapComp_inv]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  have L2 : (α_ _ _ _).inv ≫ ((tensorFun B).mapComp (𝟙 X ×ₘ p) (𝟙 X ×ₘ s)).inv ▷ (tensorFun B).map (f ×ₘ y) ≫
      ((tensorFun B).mapComp ((𝟙 X ×ₘ p) ≫ (𝟙 X ×ₘ s)) (f ×ₘ y)).inv =
      (tensorFun B).map (𝟙 X ×ₘ p) ◁ ((tensorFun B).mapComp (𝟙 X ×ₘ s) (f ×ₘ y)).inv ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ p) ((𝟙 X ×ₘ s) ≫ (f ×ₘ y))).inv ≫ (tensorFun B).map₂ (α_ _ _ _).inv := by
    rw [mapComp_inv_whiskerRight_comp_mapComp_inv, Iso.inv_hom_id_assoc]
  simp only [whiskerNatLeft, tensorIdCompLeft, tensorLeftComp, compTensorLeftId, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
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
  · show 𝟙 X ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α_ _ _ _).inv ≫ (λ_ f).hom ▷ 𝟙 X' =
      (α_ _ _ _).inv ≫ (λ_ (𝟙 X)).hom ▷ f ≫ (λ_ f).hom ≫ 𝟙 f ≫ (ρ_ f).inv
    simp
  · show p ◁ n.inv ≫ (α_ _ _ _).inv ≫ 𝟙 (p ≫ x) ▷ s' =
      (α_ _ _ _).inv ≫ 𝟙 (p ≫ s) ▷ y ≫ 𝟙 ((p ≫ s) ≫ y) ≫ ((α_ _ _ _).hom ≫ p ◁ n.inv ≫ (α_ _ _ _).inv) ≫ 𝟙 ((p ≫ x) ≫ s')
    simp

end Weak

section UnitTail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `R_{I⊗I} ◁ υ = θ₃`: `υ` is the left cancellation of `θ₃` along the adjoint equivalence `R_{I⊗I}` (`UnitorsAgree`), and
whiskering by `R_{I⊗I}` undoes the cancellation (`Equivalence.whiskerLeft_leftCancel`). -/
theorem runit_whiskerLeft_unitorsAgree :
    runit (unitObj B ⊗ unitObj B) ◁ unitorsAgreeIso.hom = unitorsAgreeStep₃.hom :=
  ((runitEquiv B).app (unitObj B ⊗ unitObj B)).whiskerLeft_leftCancel unitorsAgreeStep₃.hom

/-- `θ₂ ▷ R_I = (υ ⊗ U_I) ▷ R_I`: `R_{I⊗I} ◁ υ = θ₃` against the naturality of `R` in the 1-cell at `υ` (`runitNat_natural`). -/
theorem unitorsAgreeStep₂_whiskerRight_runit :
    unitorsAgreeStep₂.hom ▷ runit (unitObj B) =
      (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B) := by
  have h := runit_whiskerLeft_unitorsAgree (B := B)
  have hN := runitNat_natural (unitorsAgreeIso (B := B)).hom
  rw [← cancel_mono (runitNat (runit (unitObj B))).hom, hN, h]
  simp only [unitorsAgreeStep₃, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.hom_inv_id_assoc]

/-- `θ₁ ▷ R_I ; L_{R_I}⁻¹ ; (U_I ⊗ R_I) ◁ υ = (U_I ⊗ υ) ▷ R_I`: `θ₁ ▷ L_I = L_{L_I}` (`θ₁` is the right cancellation of `L_{L_I}` along
`L_I`) and the naturality of `L` in the 1-cell at `υ` (`DualPair.lunitNat_natural`). -/
theorem unitorsAgreeStep₁_lunitNat_runit :
    unitorsAgreeStep₁.hom ▷ runit (unitObj B) ≫ (lunitNat (runit (unitObj B))).inv ≫
        (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom =
      (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.hom) ▷ runit (unitObj B) := by
  have hS : unitorsAgreeStep₁.hom ▷ lunit (unitObj B) = (lunitNat (lunit (unitObj B))).hom :=
    ((lunitEquiv B).app (unitObj B)).whiskerRight_rightCancel (lunitNat (lunit (unitObj B))).hom
  have hN := DualPair.lunitNat_natural (unitorsAgreeIso (B := B)).hom
  rw [← cancel_epi ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ◁ unitorsAgreeIso.hom), ← Category.assoc,
    whisker_exchange unitorsAgreeStep₁.hom unitorsAgreeIso.hom, hS, Category.assoc, ← reassoc_of% hN,
    Iso.hom_inv_id_assoc]
  exact (whisker_exchange _ _).symm

/-- **`R` at `R_I`.** `runitNat (runit I) : (R_I ⊗ U_I) ⊙ R_I ≅ R_{I⊗I} ⊙ R_I` is `μ_{I,I}`, `U_I ⊗ υ` under `a_{I,I,I}` and `ρ_{I,I}⁻¹`,
whiskered by `R_I`: the unit loop (L0) at `r := I` (`leftTwoUnitor_rightTwoUnitor_loop`), which reads `R` at `L_I` through
`L` at `R_I`, transported from `L_I` to `R_I` along `υ` (`runitNat_natural`, `unitorsAgreeStep₂_whiskerRight_runit`,
`unitorsAgreeStep₁_lunitNat_runit`). -/
theorem runitNat_runit_eq_middleTwoUnitor :
    runitNat (runit (unitObj B)) =
      whiskerRightIso (middleTwoUnitor (unitObj B) (unitObj B) ≪≫
        whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) unitorsAgreeIso)) ≪≫
        (rightTwoUnitor (unitObj B) (unitObj B)).symm) (runit (unitObj B)) := by
  have hL0 := leftTwoUnitor_rightTwoUnitor_loop (unitObj B)
  have hN := runitNat_natural (unitorsAgreeIso (B := B)).hom
  have hD2 := unitorsAgreeStep₂_whiskerRight_runit (B := B)
  have hS1 := unitorsAgreeStep₁_lunitNat_runit (B := B)
  have h1 : (runitNat (runit (unitObj B))).hom =
      unitorsAgreeStep₂.inv ▷ runit (unitObj B) ≫ (runitNat (lunit (unitObj B))).hom ≫
        runit (unitObj B ⊗ unitObj B) ◁ unitorsAgreeIso.hom := by
    rw [← hN, ← hD2, inv_hom_whiskerRight_assoc]
  have h2 : (runitNat (lunit (unitObj B))).hom =
      (leftTwoUnitor (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (α_ _ _ _).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁ (lunitNat (runit (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
        (rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) := by
    rw [← cancel_epi ((leftTwoUnitor (unitObj B) (unitObj B)).inv ▷ runit (unitObj B)), inv_hom_whiskerRight_assoc,
      ← cancel_mono ((rightTwoUnitor (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁ (lunitNat (runit (unitObj B))).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc]
    rw [hL0]
    simp
  ext
  simp only [whiskerRightIso_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [h1, h2, unitorsAgreeStep₂_inv]
  calc _ = (middleTwoUnitor (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (α_ _ _ _).hom ≫
          assoc (unitObj B) (unitObj B) (unitObj B) ◁
            (unitorsAgreeStep₁.hom ▷ runit (unitObj B) ≫ (lunitNat (runit (unitObj B))).inv) ≫ (α_ _ _ _).inv ≫
          ((rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ≫
            runit (unitObj B ⊗ unitObj B) ◁ unitorsAgreeIso.hom) := by
        simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
        bicategory
    _ = (middleTwoUnitor (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (α_ _ _ _).hom ≫
          assoc (unitObj B) (unitObj B) (unitObj B) ◁
            (unitorsAgreeStep₁.hom ▷ runit (unitObj B) ≫ (lunitNat (runit (unitObj B))).inv ≫
              (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ◁ unitorsAgreeIso.hom) ≫ (α_ _ _ _).inv ≫
          (rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ runit (unitObj B) := by
        rw [← whisker_exchange (rightTwoUnitor (unitObj B) (unitObj B)).inv unitorsAgreeIso.hom]
        bicategory
    _ = _ := by
        rw [hS1]
        bicategory

/-- **The unit tail at `(I, I)`.** On `a_{I,I,I} ⊙ (U_I ⊗ R_I) ⊙ L_I`: `ρ_{I,I}⁻¹ ▷ L_I`, the naturality of `R` at `L_I` backwards,
`υ⁻¹` on the last strand and `lunitUnitMerge` (`(υ ⊗ U_I) ▷ L_I ; μ_{I,I} ▷ L_I`) compose to `(U_I ⊗ υ⁻¹) ▷ L_I` under `a_{I,I,I}`:
`R` at `R_I` is `μ_{I,I}`, `U_I ⊗ υ`, `ρ_{I,I}⁻¹` (`runitNat_runit_eq_middleTwoUnitor`), and `R` at `L_I` is `R` at `R_I` transported
along `υ` (`runitNat_natural`). -/
theorem rightTwoUnitor_runitNat_lunit_unitorsAgree :
    (rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ≫ (runitNat (lunit (unitObj B))).inv ≫
        (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv ≫ lunitUnitMerge.hom =
      (α_ _ _ _).hom ≫ assoc (unitObj B) (unitObj B) (unitObj B) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ▷ lunit (unitObj B)) := by
  have hN := runitNat_natural (unitorsAgreeIso (B := B)).hom
  have hN' : (runitNat (lunit (unitObj B))).inv ≫
      (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B) =
      runit (unitObj B ⊗ unitObj B) ◁ unitorsAgreeIso.hom ≫ (runitNat (runit (unitObj B))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hN, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hR : (runitNat (runit (unitObj B))).inv =
      ((rightTwoUnitor (unitObj B) (unitObj B)).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ≫
        (middleTwoUnitor (unitObj B) (unitObj B)).inv) ▷ runit (unitObj B) := by
    rw [runitNat_runit_eq_middleTwoUnitor]
    simp only [whiskerRightIso_inv, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
  simp only [lunitUnitMerge, bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ⊗≫ (runitNat (lunit (unitObj B))).inv ⊗≫
          ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv ≫
            (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          (middleTwoUnitor (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ⊗≫
          ((runitNat (lunit (unitObj B))).inv ≫
            (tensorFun B).map₂ (unitorsAgreeIso.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit (unitObj B)) ⊗≫
          (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv ⊗≫
          (middleTwoUnitor (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ ((rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ≫
            runit (unitObj B ⊗ unitObj B) ◁ unitorsAgreeIso.hom) ⊗≫
          (runitNat (runit (unitObj B))).inv ⊗≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv ⊗≫
          (middleTwoUnitor (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [hN']
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ◁ unitorsAgreeIso.hom ⊗≫
          ((rightTwoUnitor (unitObj B) (unitObj B)).inv ≫ (rightTwoUnitor (unitObj B) (unitObj B)).hom) ▷ runit (unitObj B) ⊗≫
          (assoc (unitObj B) (unitObj B) (unitObj B) ◁
            (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv)) ▷ runit (unitObj B) ⊗≫
          ((middleTwoUnitor (unitObj B) (unitObj B)).inv ▷ runit (unitObj B) ≫
            (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv) ⊗≫
          (middleTwoUnitor (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (rightTwoUnitor (unitObj B) (unitObj B)).inv unitorsAgreeIso.hom, hR]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ◁ unitorsAgreeIso.hom ≫
            (assoc (unitObj B) (unitObj B) (unitObj B) ◁
              (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv)) ▷ runit (unitObj B)) ⊗≫
          (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ◁ unitorsAgreeIso.inv ⊗≫
          ((middleTwoUnitor (unitObj B) (unitObj B)).inv ≫ (middleTwoUnitor (unitObj B) (unitObj B)).hom) ▷ lunit (unitObj B) ⊗≫
          𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, ← whisker_exchange (middleTwoUnitor (unitObj B) (unitObj B)).inv unitorsAgreeIso.inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ◁
            (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv)) ▷ lunit (unitObj B) ⊗≫
          ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ◁ unitorsAgreeIso.hom ≫
            (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ◁ unitorsAgreeIso.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, whisker_exchange]
        bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv]
        simp only [rightTwoUnitorTgt]
        bicategory

end UnitTail

section Main

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(G4)** — `evalGen` at the tensor pair `(Q, Y' ⊗ Y)` with the evaluator `(e₁ ⊗ e₂) ⊙ L_I` (`e₁ : Q ⟶ I`, `e₂ : Y' ⊗ Y ⟶ I`), slot
`g : A ⟶ I`, read on to the bottom route's tail (`υ⁻¹`, `compTensorRightId⁻¹`, `lunitUnitMerge`, `assocNat e₁ e₂ g` — the pieces of
`evalTail`), equals: the slot block of `(Y' ⊗ Y)` opened to its window inside `U_Q ⊗ (−)` (`evalWindow Y' Y g`), `tensorIdCompLeft`
(`(U_Q ⊗ W) ⊙ (e₁ ⊗ e₂) = e₁ ⊗ (W ⊙ e₂)`), `e₁ ⊗ (evalGen e₂ g ; υ⁻¹)` — the `(Y', Y)`-evaluation of `g` inside `e₁ ⊗ (−)` —, and
`compTensorLeftId⁻¹`. Both sides: `a_{Q,Y'⊗Y,A} ⊙ (U_Q ⊗ (U_{Y'⊗Y} ⊗ g)) ⊙ (U_Q ⊗ R_{Y'⊗Y}) ⊙ (e₁ ⊗ e₂) ⊙ L_I ⟶ a ⊙ (e₁ ⊗ (e₂ ⊗ g)) ⊙ (U_I ⊗ L_I) ⊙ L_I`.
Proof: unfold `evalGen ((e₁ ⊗ e₂) ⊙ L_I) g` and `evalGen e₂ g`; `k16Gen Q (Y' ⊗ Y) g` against `k16Gen Y' Y g` under `e₁ ⊗ (−)`: `assocNat`'s
pseudonaturality `assocNat (𝟙 Q) (𝟙 (Y'⊗Y)) g ; assocNat e₁ e₂ (𝟙 I)` vs `assocNat e₁ e₂ g` (`assocNat_comp`/`assocNat_natural₁₂`) with
`tensorIdLeft`; `rightTwoUnitor Q (Y' ⊗ Y)` against `rightTwoUnitor Y' Y` and `runitNat (e₁ ⊗ e₂)`: `rightTwoUnitor_naturality (e₁, e₂)` (the
axiom `ρ` natural: `rightTwoUnitorSrcNat = rightTwoUnitorTgtNat` through `ρ`) — this is where the pair `(Q, Y'Y)` meets `(I, I)`;
`runitNat ((e₁ ⊗ e₂) ⊙ L_I)` by `UnitNatComp`, `unitBlockMerge ((e₁ ⊗ e₂) ⊙ L_I) g` by `UnitBlockMergeComp`; the unit tail at `I`:
`runitNat L_I`, `rightTwoUnitor I I`, `υ` and `lunitUnitMerge` (its definition is `υ ⊗ U` and Stay's `μ`-form at `I`) — the triangle `ρ_I`–`λ_I`
coherence at `(I, I)`. -/
theorem evalGen_tensor_evaluator {Q Y' Y A : B} (e₁ : Q ⟶ unitObj B) (e₂ : Y' ⊗ Y ⟶ unitObj B) (g : A ⟶ unitObj B) :
    (evalGen ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) g ⊗≫
      (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫
      (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫
      ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫
      (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ :
      assoc Q (Y' ⊗ Y) A ≫ (𝟙 Q ⊗ₘ (𝟙 (Y' ⊗ Y) ⊗ₘ g)) ≫ (𝟙 Q ⊗ₘ runit (Y' ⊗ Y)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B) ⟶
        assoc Q (Y' ⊗ Y) A ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ g)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) =
    𝟙 _ ⊗≫
      assoc Q (Y' ⊗ Y) A ◁ (((tensorLeftComp Q (𝟙 (Y' ⊗ Y) ⊗ₘ g) (runit (Y' ⊗ Y))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Y' Y g).hom)) ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B))) ⊗≫
      assoc Q (Y' ⊗ Y) A ◁
        ((tensorIdCompLeft e₁ (assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) e₂).hom ▷ lunit (unitObj B)) ⊗≫
      assoc Q (Y' ⊗ Y) A ◁ (((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((α_ _ _ _).hom ≫ assoc Y' Y A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) :
          e₁ ⊗ₘ ((assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) ≫ e₂) ⟶
            e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
      assoc Q (Y' ⊗ Y) A ◁ (((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) :
          e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
      assoc Q (Y' ⊗ Y) A ◁ ((compTensorLeftId e₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  -- the window pair inside `e₁ ⊗ −`: `evalWindow Y' Y g` opened and closed again by `evalGen e₂ g`
  have hW : (evalWindow Y' Y g).hom ▷ e₂ ≫ (α_ _ _ _).hom ≫ assoc Y' Y A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g =
      (α_ _ _ _).hom ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ g) ◁ (runitNat e₂).inv ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge e₂ g).hom ▷ runit (unitObj B) := by
    rw [evalGen_eq_evalWindow]
    calc _ = 𝟙 _ ⊗≫ ((evalWindow Y' Y g).hom ≫ (evalWindow Y' Y g).inv) ▷ e₂ ⊗≫
            (𝟙 (Y' ⊗ Y) ⊗ₘ g) ◁ (runitNat e₂).inv ⊗≫ (unitBlockMerge e₂ g).hom ▷ runit (unitObj B) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, id_whiskerRight]
          bicategory
  -- the right-hand side's content under `a_{Q,Y'⊗Y,A} ◁ (− ▷ L_I)`, reduced to `whiskerNatLeft_inv_tensorIdCompLeft`
  have hΦ : (α_ _ _ _).inv ≫
      (tensorLeftComp Q (𝟙 (Y' ⊗ Y) ⊗ₘ g) (runit (Y' ⊗ Y))).hom ▷ (e₁ ⊗ₘ e₂) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Y' Y g).hom) ▷ (e₁ ⊗ₘ e₂) ≫
      (tensorIdCompLeft e₁ (assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) e₂).hom ≫
      ((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((α_ _ _ _).hom ≫ assoc Y' Y A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) :
        e₁ ⊗ₘ ((assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) ≫ e₂) ⟶
          e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ≫
      ((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) :
        e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ≫
      (compTensorLeftId e₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv =
      (𝟙 Q ⊗ₘ (𝟙 (Y' ⊗ Y) ⊗ₘ g)) ◁ (whiskerNatLeft e₁ (runitNat e₂)).inv ≫ (α_ _ _ _).inv ≫
      ((tensorIdCompLeft e₁ (𝟙 (Y' ⊗ Y) ⊗ₘ g) (e₂ ⊗ₘ 𝟙 (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 e₁ ×ₘ (unitBlockMerge e₂ g).hom)) ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫
      (e₁ ⊗ₘ (e₂ ⊗ₘ g)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) := by
    have hinner : (𝟙 e₁ ×ₘ ((evalWindow Y' Y g).hom ▷ e₂)) ≫
        (𝟙 e₁ ×ₘ ((α_ _ _ _).hom ≫ assoc Y' Y A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) =
        (𝟙 e₁ ×ₘ ((α_ _ _ _).hom ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ g) ◁ (runitNat e₂).inv ≫ (α_ _ _ _).inv)) ≫
          (𝟙 e₁ ×ₘ ((unitBlockMerge e₂ g).hom ▷ runit (unitObj B))) := by
      refine Prod.ext ?_ ?_
      · show 𝟙 e₁ ≫ 𝟙 e₁ = 𝟙 e₁ ≫ 𝟙 e₁
        rfl
      · show (evalWindow Y' Y g).hom ▷ e₂ ≫ (α_ _ _ _).hom ≫ assoc Y' Y A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g =
          ((α_ _ _ _).hom ≫ (𝟙 (Y' ⊗ Y) ⊗ₘ g) ◁ (runitNat e₂).inv ≫ (α_ _ _ _).inv) ≫
            (unitBlockMerge e₂ g).hom ▷ runit (unitObj B)
        rw [hW]
        simp only [Category.assoc]
    rw [tensorIdCompLeft_natural_left_assoc, compTensorLeftId_inv_natural, ← PrelaxFunctor.map₂_comp_assoc, hinner,
      PrelaxFunctor.map₂_comp_assoc, compTensorLeftId_inv_natural_left_assoc,
      ← reassoc_of% (whiskerNatLeft_inv_tensorIdCompLeft e₁ (𝟙 (Y' ⊗ Y) ⊗ₘ g) (runitNat e₂))]
    simp only [comp_whiskerRight, Category.assoc]
  -- the modification axiom of `ρ` at `(e₁, e₂)`, read backwards
  have hρ : (rightTwoUnitor Q (Y' ⊗ Y)).inv ▷ (e₁ ⊗ₘ e₂) ≫ (runitNat (e₁ ⊗ₘ e₂)).inv =
      (α_ _ _ _).hom ≫ assoc Q (Y' ⊗ Y) (unitObj B) ◁ (whiskerNatLeft e₁ (runitNat e₂)).inv ≫ (α_ _ _ _).inv ≫
        (assocNat e₁ e₂ (𝟙 (unitObj B))).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ (α_ _ _ _).hom ≫
        ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor (unitObj B) (unitObj B)).inv := by
    have h0 := rightTwoUnitor_naturality_inv e₁ e₂
    rw [rightTwoUnitorTgtNat_inv_eq] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  -- the merges after the shift: `unitBlockMerge L_I g`, `tensorIdCompRight`, `compTensorRightId⁻¹` against `υ⁻¹` collapse to `blockUnitMerge`
  have hbI : (blockInterchange (e₁ ⊗ₘ e₂) g).hom ≫ (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom = (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom := by
    simp [blockInterchange]
  have hM : 𝟙 (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ≫ ((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
          runit (unitObj B)) ⊗≫
        ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ ((unitBlockMerge (lunit (unitObj B)) g).hom ▷ runit (unitObj B)) ⊗≫
        (tensorIdCompRight g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).hom ▷ runit (unitObj B) ⊗≫
        (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫
        (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫
        𝟙 (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) =
      𝟙 (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ≫ ((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
          runit (unitObj B)) ⊗≫
        ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ (((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
          unitorsAgreeIso.inv) ⊗≫
        (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom ▷ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        𝟙 (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) := by
    have h1 := blockUnitMerge_compTensorRightId (e₁ ⊗ₘ e₂) (lunit (unitObj B)) g
    have h2 : (tensorIdCompRight g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).hom ≫
        (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv =
        ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ (unitBlockMerge (lunit (unitObj B)) g).inv ≫ (α_ _ _ _).inv ≫
          (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h1, whiskerLeft_inv_hom_assoc]
    calc _ = 𝟙 _ ⊗≫ ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ ((unitBlockMerge (lunit (unitObj B)) g).hom ▷ runit (unitObj B)) ⊗≫
            ((tensorIdCompRight g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).hom ▷ runit (unitObj B) ≫
              (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv) ⊗≫
            (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ ((unitBlockMerge (lunit (unitObj B)) g).hom ▷ runit (unitObj B)) ⊗≫
            (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ≫ (lunit (unitObj B) ⊗ₘ g)) ◁ unitorsAgreeIso.inv ⊗≫
            ((tensorIdCompRight g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).hom ≫
              (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv) ▷ lunit (unitObj B) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (tensorIdCompRight g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).hom unitorsAgreeIso.inv]
          bicategory
      _ = 𝟙 _ ⊗≫ ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ ((unitBlockMerge (lunit (unitObj B)) g).hom ▷ runit (unitObj B)) ⊗≫
            ((((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ≫ (lunit (unitObj B) ⊗ₘ g)) ◁ unitorsAgreeIso.inv ≫
              (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ (unitBlockMerge (lunit (unitObj B)) g).inv) ▷ lunit (unitObj B)) ⊗≫
            (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom ▷ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
          rw [h2]
          bicategory
      _ = 𝟙 _ ⊗≫ ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁
              (((unitBlockMerge (lunit (unitObj B)) g).hom ≫ (unitBlockMerge (lunit (unitObj B)) g).inv) ▷
                runit (unitObj B)) ⊗≫
            ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ (((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
              unitorsAgreeIso.inv) ⊗≫
            (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom ▷ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ (unitBlockMerge (lunit (unitObj B)) g).inv) unitorsAgreeIso.inv]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          bicategory
  have hK := k16Gen_assocNat_pair e₁ e₂ g
  have hU := rightTwoUnitor_runitNat_lunit_unitorsAgree (B := B)
  rw [evalGen_comp_evaluator_shift (e₁ ⊗ₘ e₂) (lunit (unitObj B)) g, shiftCell, evalGen_eq_evalWindow (lunit (unitObj B)) g]
  calc _ = 𝟙 _ ⊗≫ (evalWindow Q (Y' ⊗ Y) g).inv ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁ ((runitNat (e₁ ⊗ₘ e₂)).inv ▷ lunit (unitObj B)) ⊗≫
          (blockInterchange (e₁ ⊗ₘ e₂) g).hom ▷ (runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ (((evalWindow (unitObj B) (unitObj B) g).hom ≫ (evalWindow (unitObj B) (unitObj B) g).inv) ▷
            lunit (unitObj B)) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ ((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g) ◁ (runitNat (lunit (unitObj B))).inv) ⊗≫
          (𝟙 (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ≫ ((𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
              runit (unitObj B)) ⊗≫
            ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ◁ ((unitBlockMerge (lunit (unitObj B)) g).hom ▷ runit (unitObj B)) ⊗≫
            (tensorIdCompRight g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).hom ▷ runit (unitObj B) ⊗≫
            (((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗ₘ g) ◁ unitorsAgreeIso.inv ⊗≫
            (compTensorRightId g (e₁ ⊗ₘ e₂) (lunit (unitObj B))).inv ▷ lunit (unitObj B) ⊗≫
            𝟙 (((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow Q (Y' ⊗ Y) g).inv ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁ ((runitNat (e₁ ⊗ₘ e₂)).inv ▷ lunit (unitObj B)) ⊗≫
          ((blockInterchange (e₁ ⊗ₘ e₂) g).hom ▷ (runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ≫
            (((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 A) ≫ (𝟙 (unitObj B ⊗ unitObj B) ⊗ₘ g)) ◁
              ((runitNat (lunit (unitObj B))).inv ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv) ≫
            (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom ▷ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hM, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (evalWindow Q (Y' ⊗ Y) g).inv ▷ ((e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁ ((runitNat (e₁ ⊗ₘ e₂)).inv ▷ lunit (unitObj B)) ⊗≫
          (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷ (runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁
            ((runitNat (lunit (unitObj B))).inv ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (blockUnitMerge (e₁ ⊗ₘ e₂) g).hom
          ((runitNat (lunit (unitObj B))).inv ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv),
          ← comp_whiskerRight_assoc, hbI]
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen Q (Y' ⊗ Y) g).hom ▷ ((𝟙 Q ⊗ₘ runit (Y' ⊗ Y)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            (((rightTwoUnitor Q (Y' ⊗ Y)).inv ▷ (e₁ ⊗ₘ e₂) ≫ (runitNat (e₁ ⊗ₘ e₂)).inv) ▷ lunit (unitObj B)) ⊗≫
          (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷ (runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁
            ((runitNat (lunit (unitObj B))).inv ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [evalWindow_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen Q (Y' ⊗ Y) g).hom ▷ ((𝟙 Q ⊗ₘ runit (Y' ⊗ Y)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            ((assoc Q (Y' ⊗ Y) (unitObj B) ◁ (whiskerNatLeft e₁ (runitNat e₂)).inv) ▷ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            (((assocNat e₁ e₂ (𝟙 (unitObj B))).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          (((𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ≫ ((e₁ ⊗ₘ e₂) ⊗ₘ 𝟙 (unitObj B))) ◁
              ((rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B)) ≫
            (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷ (runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B))) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁
            ((runitNat (lunit (unitObj B))).inv ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁ lunitUnitMerge.hom ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hρ]
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen Q (Y' ⊗ Y) g).hom ▷ ((𝟙 Q ⊗ₘ runit (Y' ⊗ Y)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            ((assoc Q (Y' ⊗ Y) (unitObj B) ◁ (whiskerNatLeft e₁ (runitNat e₂)).inv) ▷ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            (((assocNat e₁ e₂ (𝟙 (unitObj B))).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷
            ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫ lunit (unitObj B)) ⊗≫
          ((e₁ ⊗ₘ e₂) ⊗ₘ g) ◁
            ((rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ≫ (runitNat (lunit (unitObj B))).inv ≫
              (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.inv ≫ lunitUnitMerge.hom) ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom
          ((rightTwoUnitor (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B))]
        bicategory
    _ = 𝟙 _ ⊗≫ (k16Gen Q (Y' ⊗ Y) g).hom ▷ ((𝟙 Q ⊗ₘ runit (Y' ⊗ Y)) ≫ (e₁ ⊗ₘ e₂) ≫ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            ((assoc Q (Y' ⊗ Y) (unitObj B) ◁ (whiskerNatLeft e₁ (runitNat e₂)).inv) ▷ lunit (unitObj B)) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            (((assocNat e₁ e₂ (𝟙 (unitObj B))).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷
            ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫ lunit (unitObj B)) ⊗≫
          ((((e₁ ⊗ₘ e₂) ⊗ₘ g) ≫ assoc (unitObj B) (unitObj B) (unitObj B)) ◁
              ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ▷ lunit (unitObj B)) ≫
            (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫ 𝟙 _ := by
        rw [hU]
        bicategory
    _ = 𝟙 _ ⊗≫ ((k16Gen Q (Y' ⊗ Y) g).hom ▷ (((𝟙 Q ⊗ₘ runit (Y' ⊗ Y)) ≫ (e₁ ⊗ₘ e₂)) ≫ lunit (unitObj B)) ≫
            ((𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ≫ assoc Q (Y' ⊗ Y) (unitObj B)) ◁
              ((whiskerNatLeft e₁ (runitNat e₂)).inv ▷ lunit (unitObj B))) ⊗≫
          (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁
            (((assocNat e₁ e₂ (𝟙 (unitObj B))).inv ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ▷ lunit (unitObj B)) ⊗≫
          (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷
            ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫ lunit (unitObj B)) ⊗≫
          (assocNat e₁ e₂ g).hom ▷ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
          (assoc Q (Y' ⊗ Y) A ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ g))) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocNat e₁ e₂ g).hom
          ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ▷ lunit (unitObj B))]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Q (Y' ⊗ Y) A ≫ (𝟙 Q ⊗ₘ (𝟙 (Y' ⊗ Y) ⊗ₘ g))) ◁
            ((whiskerNatLeft e₁ (runitNat e₂)).inv ▷ lunit (unitObj B)) ⊗≫
          ((k16Gen Q (Y' ⊗ Y) g).hom ▷ (e₁ ⊗ₘ (e₂ ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
            (𝟙 (Q ⊗ (Y' ⊗ Y)) ⊗ₘ g) ◁ (assocNat e₁ e₂ (𝟙 (unitObj B))).inv ≫ (α_ _ _ _).inv ≫
            (unitBlockMerge (e₁ ⊗ₘ e₂) g).hom ▷ assoc (unitObj B) (unitObj B) (unitObj B) ≫ (assocNat e₁ e₂ g).hom) ▷
            ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
          (assoc Q (Y' ⊗ Y) A ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ g))) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k16Gen Q (Y' ⊗ Y) g).hom ((whiskerNatLeft e₁ (runitNat e₂)).inv ▷ lunit (unitObj B))]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Q (Y' ⊗ Y) A ≫ (𝟙 Q ⊗ₘ (𝟙 (Y' ⊗ Y) ⊗ₘ g))) ◁
            ((whiskerNatLeft e₁ (runitNat e₂)).inv ▷ lunit (unitObj B)) ⊗≫
          ((α_ _ _ _).hom ≫ assoc Q (Y' ⊗ Y) A ◁
            ((tensorIdCompLeft e₁ (𝟙 (Y' ⊗ Y) ⊗ₘ g) (e₂ ⊗ₘ 𝟙 (unitObj B))).hom ≫
              (tensorFun B).map₂ (𝟙 e₁ ×ₘ (unitBlockMerge e₂ g).hom))) ▷
            ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
          (assoc Q (Y' ⊗ Y) A ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ g))) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv) ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ assoc Q (Y' ⊗ Y) A ◁
          (((𝟙 Q ⊗ₘ (𝟙 (Y' ⊗ Y) ⊗ₘ g)) ◁ (whiskerNatLeft e₁ (runitNat e₂)).inv ≫ (α_ _ _ _).inv ≫
            ((tensorIdCompLeft e₁ (𝟙 (Y' ⊗ Y) ⊗ₘ g) (e₂ ⊗ₘ 𝟙 (unitObj B))).hom ≫
              (tensorFun B).map₂ (𝟙 e₁ ×ₘ (unitBlockMerge e₂ g).hom)) ▷ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫
            (e₁ ⊗ₘ (e₂ ⊗ₘ g)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ unitorsAgreeIso.inv)) ▷ lunit (unitObj B)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc Q (Y' ⊗ Y) A ◁
          (((α_ _ _ _).inv ≫
            (tensorLeftComp Q (𝟙 (Y' ⊗ Y) ⊗ₘ g) (runit (Y' ⊗ Y))).hom ▷ (e₁ ⊗ₘ e₂) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ (evalWindow Y' Y g).hom) ▷ (e₁ ⊗ₘ e₂) ≫
            (tensorIdCompLeft e₁ (assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) e₂).hom ≫
            ((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((α_ _ _ _).hom ≫ assoc Y' Y A ◁ (α_ _ _ _).hom ≫ evalGen e₂ g)) :
              e₁ ⊗ₘ ((assoc Y' Y A ≫ (𝟙 Y' ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ (𝟙 Y' ⊗ₘ runit Y)) ≫ e₂) ⟶
                e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B))) ≫
            ((tensorFun B).map₂ (𝟙 e₁ ×ₘ ((e₂ ⊗ₘ g) ◁ unitorsAgreeIso.inv)) :
              e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ runit (unitObj B)) ⟶ e₁ ⊗ₘ ((e₂ ⊗ₘ g) ≫ lunit (unitObj B))) ≫
            (compTensorLeftId e₁ (e₂ ⊗ₘ g) (lunit (unitObj B))).inv) ▷ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
        rw [hΦ]
    _ = _ := by
        bicategory

end Main

end Cattrace.MonoidalBicategory
