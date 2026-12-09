import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage

/-!
# Row B2 of the hand-stage reading: the two local bridges

`b2_mate` (hsBDict3's `assocNat`-move of the block = the generic `assocInvNat⁻¹`-move after `assocUnit`; the zigzag of `a ⊣ a•`)
and `b2_split` (hsBDict2's split-then-move of the braided block = the generic move-then-split), with the unit-fix lemmas
`unitBlockMerge_symm_fixL`, `lunit_inv_mapId`, `runit_inv_mapId`. From the G4 sandbox files `proofs/b2/Mate.lean`, `proofs/b2/Split.lean`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- Row B2's dictionary bridge, local: the block `(M ⊗ U) ⊗ (N ⊗ U)` moved through an inserted `a ⊙ a•` by `assocNat` (hsBDict3's
`hsBPreIso`) equals the block moved through `a•` by `assocInvNat⁻¹` after inserting `a ⊙ a•` before it (the generic (4)'s
`hsGenBoxesDict1`), then split. -/
theorem b2_mate (d : TwoDualizableData A) (M N : A ⟶ A) :
    (ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫
        ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ _ _ _).inv ≫
        (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ _ _ _).hom ≫
        assoc A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ assocInv A d.dual (A ⊗ d.dual)) =
      (λ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫
        (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (α_ _ _ _).hom ≫
        assoc A d.dual (A ⊗ d.dual) ◁ ((assocInvNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).inv ≫
          (blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ assocInv A d.dual (A ⊗ d.dual)) := by
  rw [assocInvNat_inv_eq]
  have T : (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ assoc A d.dual (A ⊗ d.dual) ◁ (assocCounit A d.dual (A ⊗ d.dual)).hom = (λ_ (assoc A d.dual (A ⊗ d.dual))).hom ≫ (ρ_ (assoc A d.dual (A ⊗ d.dual))).inv :=
    ((assocEquiv B).app (A, d.dual, A ⊗ d.dual)).left_triangle_hom
  have E := whisker_exchange (assocUnit A d.dual (A ⊗ d.dual)).hom ((ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (assocInv A d.dual (A ⊗ d.dual))).hom)
  symm
  calc _ = (λ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ ((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ ((ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (assocInv A d.dual (A ⊗ d.dual))).hom)) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual) ≫ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)))).hom ≫
          assoc A d.dual (A ⊗ d.dual) ◁ ((α_ (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual)) ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocCounit A d.dual (A ⊗ d.dual)).hom ▷ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫ (λ_ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).hom) ≫ assoc A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ assocInv A d.dual (A ⊗ d.dual)) := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (λ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ (𝟙 _ ◁ ((ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (assocInv A d.dual (A ⊗ d.dual))).hom) ≫ (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ (assoc A d.dual (A ⊗ d.dual) ≫ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)))) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual) ≫ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)))).hom ≫
          assoc A d.dual (A ⊗ d.dual) ◁ ((α_ (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual)) ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocCounit A d.dual (A ⊗ d.dual)).hom ▷ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫ (λ_ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).hom) ≫ assoc A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ assocInv A d.dual (A ⊗ d.dual)) := by
        rw [← E]
    _ = (λ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ 𝟙 _ ◁ ((ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (assocInv A d.dual (A ⊗ d.dual))).hom) ≫ (𝟙 _ ⊗≫ (((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ assoc A d.dual (A ⊗ d.dual) ◁ (assocCounit A d.dual (A ⊗ d.dual)).hom) ▷ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))) ⊗≫ 𝟙 _) ≫ assoc A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ assocInv A d.dual (A ⊗ d.dual)) := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (λ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ 𝟙 _ ◁ ((ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫ (α_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual))).inv ≫ (assocNat M (𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫ (α_ (assoc A d.dual (A ⊗ d.dual)) (M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (assocInv A d.dual (A ⊗ d.dual))).hom) ≫ (𝟙 _ ⊗≫ ((((λ_ (assoc A d.dual (A ⊗ d.dual))).hom ≫ (ρ_ (assoc A d.dual (A ⊗ d.dual))).inv) ▷ ((M ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))) ⊗≫ 𝟙 _)) ≫ assoc A d.dual (A ⊗ d.dual) ◁ ((blockUnitMerge M (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))).inv ▷ assocInv A d.dual (A ⊗ d.dual)) := by
        rw [T]
    _ = _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

/-- The split `unitBlockMerge g y` of a block, followed by a unit fix `θ : U_X ≅ m` on the idle strand of the FIRST event
(the mirror of G3's `unitBlockMerge_symm_fix`, which fixes the second event). -/
theorem unitBlockMerge_symm_fixL {X X' Y Y' : B} (g : X ⟶ X') (y : Y ⟶ Y') {m : X ⟶ X} (θ : 𝟙 X ≅ m) :
    (unitBlockMerge g y).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl y))) (g ⊗ₘ 𝟙 Y') =
      (tensorFun B).map₂Iso (Iso.prod ((λ_ g).symm ≪≫ whiskerRightIso θ g) (ρ_ y).symm) ≪≫
        (tensorFun B).mapComp (m ×ₘ y) (g ×ₘ 𝟙 Y') := by
  have hw := (tensorFun B).map₂_whisker_right (θ.hom ×ₘ 𝟙 y : (𝟙 X ×ₘ y) ⟶ (m ×ₘ y)) (g ×ₘ 𝟙 Y')
  have hw' : ((tensorFun B).mapComp (𝟙 X ×ₘ y) (g ×ₘ 𝟙 Y')).hom ≫ (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 y) ▷ (g ⊗ₘ 𝟙 Y') =
      (tensorFun B).map₂ ((θ.hom ×ₘ 𝟙 y) ▷ (g ×ₘ 𝟙 Y')) ≫ ((tensorFun B).mapComp (m ×ₘ y) (g ×ₘ 𝟙 Y')).hom := by
    rw [hw]; simp
  ext
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  rw [hw', ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `l⁻¹` on a tensor followed by the inverse unit constraint is `⊗` applied to the strand-wise `l⁻¹` followed by the
tensorator (G3's `lunit_inv_mapId_split` without the fix). -/
theorem lunit_inv_mapId {Y Y' Z Z' : B} (y : Y ⟶ Y') (z : Z ⟶ Z') :
    (λ_ (y ⊗ₘ z)).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (Y, Z)).symm (y ⊗ₘ z) =
      (tensorFun B).map₂Iso (Iso.prod (λ_ y).symm (λ_ z).symm) ≪≫ (tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (y ×ₘ z) := by
  have hu := (tensorFun B).map₂_left_unitor (y ×ₘ z)
  have hu' : (λ_ (y ⊗ₘ z)).inv ≫ ((tensorFun B).mapId (Y, Z)).inv ▷ (y ⊗ₘ z) =
      (tensorFun B).map₂ (λ_ (y ×ₘ z)).inv ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ 𝟙 Z) (y ×ₘ z)).hom := by
    rw [← cancel_epi ((tensorFun B).map₂ (λ_ (y ×ₘ z)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Category.id_comp, hu]
    simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  exact hu'.trans (by congr 2 <;> exact Prod.ext (by simp) (by simp))

/-- The mirror: `r⁻¹` on a tensor followed by the inverse unit constraint. -/
theorem runit_inv_mapId {Y Y' Z Z' : B} (y : Y ⟶ Y') (z : Z ⟶ Z') :
    (ρ_ (y ⊗ₘ z)).symm ≪≫ whiskerLeftIso (y ⊗ₘ z) ((tensorFun B).mapId (Y', Z')).symm =
      (tensorFun B).map₂Iso (Iso.prod (ρ_ y).symm (ρ_ z).symm) ≪≫ (tensorFun B).mapComp (y ×ₘ z) (𝟙 Y' ×ₘ 𝟙 Z') := by
  have hu := (tensorFun B).map₂_right_unitor (y ×ₘ z)
  have hu' : (ρ_ (y ⊗ₘ z)).inv ≫ (y ⊗ₘ z) ◁ ((tensorFun B).mapId (Y', Z')).inv =
      (tensorFun B).map₂ (ρ_ (y ×ₘ z)).inv ≫ ((tensorFun B).mapComp (y ×ₘ z) (𝟙 Y' ×ₘ 𝟙 Z')).hom := by
    rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (y ×ₘ z)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
      PrelaxFunctor.map₂_id, Category.id_comp, hu]
    simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  exact hu'.trans (by congr 2 <;> exact Prod.ext (by simp) (by simp))

theorem b2_split (d : TwoDualizableData A) (M N : A ⟶ A) :
    (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ≫ (α_ _ _ _).hom ≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ≫
          assoc A d.dual (A ⊗ d.dual) ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom) ≫ (α_ _ _ _).inv ≫
        ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom) ▷ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (α_ _ _ _).hom =
      (assocNat N (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ≫
        assoc A d.dual (A ⊗ d.dual) ◁ (unitBlockMerge N (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))).inv := by
  rw [assocNat_split (λ_ N).symm (λ_ (𝟙 d.dual)).symm (ρ_ (M ⊗ₘ 𝟙 d.dual)).symm]
  -- the split tensorators are the dictionary's merges with the unit fixes on the idle strands
  have hc1 : (λ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (A, d.dual)).symm (N ⊗ₘ 𝟙 d.dual) =
      (tensorFun B).map₂Iso (Iso.prod (λ_ N).symm (λ_ (𝟙 d.dual)).symm) ≪≫ (tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 d.dual) (N ×ₘ 𝟙 d.dual) := by
    exact lunit_inv_mapId N (𝟙 d.dual)
  have h1 : (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ N).symm (λ_ (𝟙 d.dual)).symm) ≪≫ (tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 d.dual) (N ×ₘ 𝟙 d.dual)) (ρ_ (M ⊗ₘ 𝟙 d.dual)).symm) ≪≫ (tensorFun B).mapComp ((𝟙 A ⊗ₘ 𝟙 d.dual) ×ₘ (M ⊗ₘ 𝟙 d.dual)) ((N ⊗ₘ 𝟙 d.dual) ×ₘ 𝟙 (A ⊗ d.dual)) = (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual)).symm (Iso.refl (M ⊗ₘ 𝟙 d.dual)))) ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) := by
    rw [unitBlockMerge_symm_fixL (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual) ((tensorFun B).mapId (A, d.dual)).symm, hc1]
    rfl
  have hc2 : (ρ_ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))).symm ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm =
      (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 d.dual)).symm (ρ_ (M ⊗ₘ 𝟙 d.dual)).symm) ≪≫ (tensorFun B).mapComp (𝟙 d.dual ×ₘ (M ⊗ₘ 𝟙 d.dual)) (𝟙 d.dual ×ₘ 𝟙 (A ⊗ d.dual)) := by
    rw [show (λ_ (𝟙 d.dual)) = (ρ_ (𝟙 d.dual)) from Iso.ext (unitors_equal)]
    exact runit_inv_mapId (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)
  have h2 : (tensorFun B).map₂Iso (Iso.prod (λ_ N).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 d.dual)).symm (ρ_ (M ⊗ₘ 𝟙 d.dual)).symm) ≪≫ (tensorFun B).mapComp (𝟙 d.dual ×ₘ (M ⊗ₘ 𝟙 d.dual)) (𝟙 d.dual ×ₘ 𝟙 (A ⊗ d.dual)))) ≪≫ (tensorFun B).mapComp (𝟙 A ×ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) (N ×ₘ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual))) = (unitBlockMerge N (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))).symm ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) ((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm)) := by
    rw [unitBlockMerge_symm_fix N (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm, hc2]
    rfl
  rw [h1, h2]
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, Iso.hom_inv_id, Iso.inv_hom_id]
  have hL : ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (A, d.dual)).symm (Iso.refl (M ⊗ₘ 𝟙 d.dual)))).hom =
      (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv := by simp [tensorIdLeft]
  have hR : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) ((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm)).inv =
      (tensorIdRight N d.dual (A ⊗ d.dual)).hom := by simp [tensorIdRight]
  rw [hL, hR]
  calc _ = (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ⊗≫ (((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom ≫ ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual)) ▷ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ⊗≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ⊗≫ (((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual)) ▷ (N ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom) ⊗≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual)) (tensorIdRight N d.dual (A ⊗ d.dual)).hom]
    _ = (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom ≫ (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (assoc A d.dual (A ⊗ d.dual) ≫ (N ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual))))) ⊗≫ ((((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom ≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ⊗≫ 𝟙 _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫ ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom) ⊗≫ ((assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ (N ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ (tensorIdRight N d.dual (A ⊗ d.dual)).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv (assocNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).hom, whisker_exchange (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom (tensorIdRight N d.dual (A ⊗ d.dual)).hom]
    _ = _ := by
        simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end

end TwoDualizableData

end Cattrace
