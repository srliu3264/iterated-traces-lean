import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2

/-!
# Region 6f₃GBz: slide_W's tail in units form (brick GB, sub-brick GB-W)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick GB). `cyclicShiftSlideWHexTail` (CS's
Region6f3f1) takes `(hexSTgt R' R S' ⊗ S)[three letters] ⊙ (a_{S',R',R} ⊗ S)` to `(a•_{R',R,S'} ⊙ b_{W,S'}) ⊗ S` by the fusions, `(hexS R' R S' ⊗ S)⁻¹` and
`μ_W ⊗ S`. Read as tensorator bookkeeping (the `tensorRight_map₂_*` slot laws) it is: the fusion of the three letters, `(hexS R' R S' ⊗ S)⁻¹`, the unfusion
into `(a•_{R',R,S'} ⊗ S) ⊙ (b_{W,S'} ⊗ S) ⊙ (a•_{S',R',R} ⊗ S)`, the counit `whiskerRightEquivCounit (assocCounit S' R' R) S` on the last letter and
`a_{S',R',R} ⊗ S`, then the fusion of the first two letters. In this form the counit meets `pentVar₃`'s `(ε_{S',R',R} ⊗ S)⁻¹` and the unfusion meets the
re-fusion of `tensorRightIso₃₃ (hexS R' R S') S` (brick GB, Region6f3GBm₉). The twin of `slideWPrep_eq_units` (Region6f3PBz).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `− ⊗ U_W` on a counit: `map₂ (ε.hom ×ₘ 𝟙)` is `whiskerRightEquivCounit ε W` between the tensorator and `mapId`. -/
private theorem map₂_prod_id_counit_hom_right_RB {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp s' s W).inv ≫ (whiskerRightEquivCounit ε W).hom ≫ ((tensorFun B).mapId (Z, W)).inv := by
  simp [whiskerRightEquivCounit]

/-- **(GB-W)** `cyclicShiftSlideWHexTail` in units form: the fusion of the three letters of `hexSTgt R' R S' ⊗ S`, `(hexS R' R S' ⊗ S)⁻¹`, the unfusion into
`(a•_{R',R,S'} ⊗ S) ⊙ (b_{W,S'} ⊗ S) ⊙ (a•_{S',R',R} ⊗ S)`, the counit `whiskerRightEquivCounit (assocCounit S' R' R) S` on the last letter and `a_{S',R',R} ⊗ S`,
then the fusion of the first two letters. -/
theorem slideWHexTail_eq_units (R R' S S' : B) :
    cyclicShiftSlideWHexTail R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorRightComp₃ (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R) S ≪≫
            (trWhisk (hexS R' R S') S).symm ≪≫ (tensorRightComp₃ (assocInv R' R S') (braid (R' ⊗ R) S') (assocInv S' R' R) S).symm)
          (assoc S' R' R ⊗ₘ 𝟙 S) ≪⊗≫
        whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)) (whiskerRightEquivCounit (assocCounit S' R' R) S) ≪⊗≫
        tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftSlideWHexTail
  ext
  simp only [cyclicShiftSlideWLetter, trWhisk, tensorRightComp₃, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  repeat (first | rw [tensor_map₂_prod_id_comp_mirror] | rw [tensorRight_map₂_whiskerLeft_weak] | rw [tensorRight_map₂_associator] | rw [tensorRight_map₂_associator_inv] | rw [tensorRight_map₂_rightUnitor] | rw [map₂_prod_id_counit_hom_right_RB])
  simp only [whiskerRightEquivCounit, Iso.trans_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% (show (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).hom ▷ (assocInv S' R' R ≫ assoc S' R' R ⊗ₘ 𝟙 S) ≫
      (assocInv R' R S' ≫ braid (R' ⊗ R) S' ⊗ₘ 𝟙 S) ◁ (tensorFun B).map₂ ((assocCounit S' R' R).hom ×ₘ 𝟙 (𝟙 S)) =
      ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (braid (R' ⊗ R) S' ⊗ₘ 𝟙 S)) ◁ (tensorFun B).map₂ ((assocCounit S' R' R).hom ×ₘ 𝟙 (𝟙 S)) ≫
      (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).hom ▷ (𝟙 (S' ⊗ R' ⊗ R) ⊗ₘ 𝟙 S) from
      (whisker_exchange _ _).symm)]
  simp only [hom_inv_whiskerRight_assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
