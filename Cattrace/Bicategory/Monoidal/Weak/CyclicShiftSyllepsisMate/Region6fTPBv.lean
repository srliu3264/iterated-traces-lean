import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.PentRevVariationRoundTrips

/-!
# Region 6fTPBv: `pentRev⁻¹` as its (V1) variation (brick PB'Θ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D''Θ pair 4, brick PB'Θ). The inverse of
`pentRevShift_whiskerLeft_cancel`: `(pentRev X Y Z W)⁻¹` is the counit `whiskerLeftEquivCounit X (assocCounit Y Z W)` inserted, then
`(pentRevShift X Y Z W)⁻¹` under `X ⊗ a•_{Y,Z,W}`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `(pentRev X Y Z W)⁻¹ = λ⁻¹ ; (whiskerLeftEquivCounit X ε^a_{Y,Z,W})⁻¹ ▷ (a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}) ; α ; (X ⊗ a•_{Y,Z,W}) ◁ (pentRevShift X Y Z W)⁻¹`. -/
theorem pentRev_inv_eq (X Y Z W : B) :
    (pentRev X Y Z W).inv =
      (λ_ _).inv ≫ (whiskerLeftEquivCounit X (assocCounit Y Z W)).inv ▷ (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ≫
        (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (pentRevShift X Y Z W).inv := by
  rw [← cancel_epi (pentRev X Y Z W).hom, Iso.hom_inv_id, ← pentRevShift_whiskerLeft_cancel X Y Z W]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv]

end BraidedMonoidalBicategory
end Cattrace
