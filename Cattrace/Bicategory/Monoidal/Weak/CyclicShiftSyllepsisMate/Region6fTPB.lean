import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBo
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBc
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBm1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBm2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBm3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBm4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPBm5

/-!
# Region 6fTPB: brick PB'Θ — `cyclicShiftThetaPBpLHS` is a frame cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; DESIGN57.md §7.5.D''Θ pair 4, brick PB'Θ; CR's left-hand side
`cyclicShiftThetaPBpLHS` of Region6fT12, the frame `cyclicShiftThetaPBpFrame` of Region6fTPBf). Both sides are opened to their atoms (Region6fTPBo:
`(pentRev R R' S' S)⁻¹` as its (V1) variation by `pentRev_inv_eq`, the kill's unit as `(whiskerLeftEquivUnit R (assocUnit S' S R'))⁻¹`); the left-hand side is
converted to block form (`tpb_c`); the kill's counit `R ⊗ ε_{R',S',S}` passes R2 and cancels against the counit inside the pentagon variation (`tpb_m1`); the
kill's unit becomes the frame counit `R ⊗ ε_{S',S,R'}` by the right triangle (`tpb_head`, `tpb_m2`); R2 and the variation pass the re-closing of the hexagon
(`tpb_m3`); the frame counit passes the opening, which cancels against its re-closing (`tpb_m4`); the frame cells in block form are the frame opened
(`tpb_m5`). The twin of brick PB (Region6f3PB) with the kill's units in place of `μ_W`'s.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(PB'Θ)** `cyclicShiftThetaPBpLHS` is the frame cell `cyclicShiftThetaPBpFrame` (DESIGN57.md §7.5.D''Θ pair 4). -/
theorem thetaPBpLHS_eq_frame (R R' S S' : B) : cyclicShiftThetaPBpLHS R R' S S' = cyclicShiftThetaPBpFrame R R' S S' := by
  ext
  rw [tpb_openL, tpb_openR, tpb_c, tpb_m1, tpb_m2, tpb_m3, tpb_m4, tpb_m5]

end BraidedMonoidalBicategory
end Cattrace
