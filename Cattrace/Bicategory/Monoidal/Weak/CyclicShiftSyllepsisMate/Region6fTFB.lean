import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTFBm3c

/-!
# Region 6fTFB: brick FBΘ — `cyclicShiftThetaFPartK = cyclicShiftThetaFPartFrame`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ pair 3, the twin of brick FB).
The left-hand side is CR's `cyclicShiftThetaFPartK` (Region6fT8), the right-hand side `cyclicShiftThetaFPartFrame` (Region6fTFBa); the proof is the
six moves `fbt_mid₁a … fbt_mid₃` (Region6fTFBm1a … FBm3c: the kill's two unit insertions back to `pentVar₄` and B3's head cell (FBΘ-0, the
counit pair), the closing `(R ⊗ hexR S' S R')⁻¹` forward to the kill's opening, where the pair cancels).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(FBΘ)** The Θ-side f'-cells of `Y_Θ` with the kill's opening block are yΘ2's remaining hexagon followed by frame cells only. -/
theorem thetaFPartK_eq_frame (R R' S S' : B) : cyclicShiftThetaFPartK R R' S S' = cyclicShiftThetaFPartFrame R R' S S' := by
  rw [fbt_mid₁a, fbt_mid₁, fbt_mid₂, fbt_mid₃a, fbt_mid₃b, fbt_mid₃]

end BraidedMonoidalBicategory
end Cattrace
