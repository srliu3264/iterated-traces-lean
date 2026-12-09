import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBz

/-!
# Region 6f₃PBz: slide_W's letter preparation in units form (brick PB, sub-brick PB-W)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick PB). `cyclicShiftSlideWPrep`
(CS's Region6f3e) turns the two letters `S ⊗ a•_{R',R,S'}`, `S ⊗ b_{W,S'}` into `(S ⊗ hexSTgt R' R S') ⊙ (S ⊗ a_{S',R',R})`: the fusion, `S ⊗ μ_W⁻¹`
(`cyclicShiftSlideWLetter` inverted), the unfusion, `S ⊗ hexS R' R S'`. Read as tensorator bookkeeping (SU2's `map₂_id_prod_*_weak` kit of
Region6f3FBz) it is: the whiskered counit `whiskerLeftEquivCounit S (assocCounit S' R' R)` inverted after the two letters, then the fusion
`tensorLeftComp₃ S` of the three letters into `S ⊗ hexSSrc R' R S'` and `tlWhisk S (hexS R' R S')`. In this form the counit meets its partner in
`pentRev`'s `pentRevShift` form (`pentRevShift_whiskerLeft_cancel`) and the fusion meets the unfusion of `(tensorLeftIso₃₃ S (hexS R' R S'))⁻¹`
(brick PB, Region6f3PBa).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(PB-W)** `cyclicShiftSlideWPrep` in units form: `(whiskerLeftEquivCounit S (assocCounit S' R' R))⁻¹` after the two letters, then the fusion
`tensorLeftComp₃ S` of the three letters `S ⊗ a•_{R',R,S'}`, `S ⊗ b_{W,S'}`, `S ⊗ a•_{S',R',R}` into `S ⊗ hexSSrc R' R S'` and `tlWhisk S (hexS R' R S')`. -/
theorem slideWPrep_eq_units (R R' S S' : B) :
    cyclicShiftSlideWPrep R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
          (whiskerLeftEquivCounit S (assocCounit S' R' R)).symm ≪⊗≫
        whiskerRightIso (tensorLeftComp₃ S (assocInv R' R S') (braid (R' ⊗ R) S') (assocInv S' R' R) ≪≫ tlWhisk S (hexS R' R S'))
          (𝟙 S ⊗ₘ assoc S' R' R) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftSlideWPrep cyclicShiftSlideWPrep₀
  ext
  simp only [cyclicShiftSlideWLetter, tlWhisk, tensorLeftComp₃, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  repeat (first | rw [map₂_id_prod_comp_weak] | rw [map₂_id_prod_whiskerLeft_weak] | rw [map₂_id_prod_associator_hom_weak] | rw [map₂_id_prod_associator_inv_weak] | rw [map₂_id_prod_rightUnitor_inv_weak] | rw [map₂_id_prod_counit_inv_weak])
  simp only [whiskerLeftEquivCounit, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% (show (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')).hom ▷ (𝟙 S ⊗ₘ 𝟙 (S' ⊗ R' ⊗ R)) ≫
      (𝟙 S ⊗ₘ assocInv R' R S' ≫ braid (R' ⊗ R) S') ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit S' R' R).inv) =
      ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ◁ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ (assocCounit S' R' R).inv) ≫
      (tensorLeftComp S (assocInv R' R S') (braid (R' ⊗ R) S')).hom ▷ (𝟙 S ⊗ₘ assocInv S' R' R ≫ assoc S' R' R) from
      (whisker_exchange _ _).symm)]
  simp only [hom_inv_whiskerRight_assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
