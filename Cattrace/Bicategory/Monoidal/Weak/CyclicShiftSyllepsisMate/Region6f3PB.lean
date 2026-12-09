import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBa

/-!
# Region 6f₃PB: brick PB — `cyclicShiftPBLHS` is a frame cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D'''' brick PB, CS's left-hand side
`cyclicShiftPBLHS` of Region6f3e). `blockStrandNestedRest⁻¹` (R5⁻¹, R4⁻¹ = `(tensorLeftIso₃₃ S (hexS R' R S'))⁻¹`, R3⁻¹ = `pentRev S S' R' R`, R2⁻¹)
followed by slide_W's preparation `cyclicShiftSlideWPrep` on the first two letters is the frame cell `cyclicShiftPBFrame`: R5⁻¹, the fusion
`tensorLeftComp₃ S` of the three letters of `S ⊗ hexSTgt R' R S'`, the pentagon variation `pentRevShift S S' R' R` under `S ⊗ hexSTgt R' R S'`,
and R2⁻¹. The hexagon `S ⊗ hexS R' R S'` of R4⁻¹ cancels against the one of `cyclicShiftSlideWPrep`, and the counit `ε_{S',R',R}` that `pentRev`
spends (`pentRevShift_whiskerLeft_cancel`) is the one `μ_W⁻¹` inserts (`slideWPrep_eq_units`); the moves are `pb_segA`, `pb_segB` (Region6f3PBa).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **PB's frame**: R5⁻¹ (the a•-naturality at `(U_S, b_{R',S'}, U_R)` inverted), the fusion `tensorLeftComp₃ S` of the three letters of `S ⊗ hexSTgt R' R S'`,
the pentRev variation `pentRevShift S S' R' R` (`a•_{S,S'⊗R',R} ⊙ (a•_{S,S',R'} ⊗ R) ≅ (S ⊗ a_{S',R',R}) ⊙ a•_{S,S',W} ⊙ a•_{V,R',R}`), and R2⁻¹
(the a•-naturality at `(b_{S,S'}, U_{R'}, U_R)` inverted with the unit constraint `tensorIdRight`). -/
def cyclicShiftPBFrame (R R' S S' : B) :
    blockStrandWord S R' R S' ≅ ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R))
      (whiskerRightIso (assocInvNat (𝟙 S) (braid R' S') (𝟙 R)).symm ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R))
      (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ hexSTgt R' R S') (whiskerRightIso (pentRevShift S S' R' R) ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R))
      ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight (braid S S') R' R) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- **(PB)** `cyclicShiftPBLHS` is the frame cell `cyclicShiftPBFrame`: `pentRev` in its `pentRevShift` form and `cyclicShiftSlideWPrep` in units
form, then the two moves `pb_segA`, `pb_segB` under the shared opening (R5⁻¹ and the fusion). -/
theorem pbLHS_eq_frame (R R' S S' : B) : cyclicShiftPBLHS R R' S S' = cyclicShiftPBFrame R R' S S' := by
  ext
  simp only [cyclicShiftPBLHS, cyclicShiftPBFrame, slideWPrep_eq_units, blockStrandNestedRest, tensorLeftIso₃₃,
    tensorLeftComp₃, tlWhisk, bicategoricalIsoComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  rw [← pentRevShift_whiskerLeft_cancel S S' R' R]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  iterate 9 congr 1
  rw [reassoc_of% (pb_segA R R' S S')]
  exact pb_segB R R' S S'

end BraidedMonoidalBicategory
end Cattrace
