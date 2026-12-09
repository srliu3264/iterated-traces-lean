import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBo
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBc
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBm1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBm2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBm3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBm4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fTPBm5

/-!
# Region 6fTPBᵐ: brick PB'Θᵐ — `cyclicShiftMirrorThetaPBpLHS` is the frame cell `cyclicShiftMirrorThetaPBpFrame`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of RB's `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fTPB` (md5 6e1b134b). Pair 4 of the Θᵐ-half: the two sides
opened (Region6fTPBoᵐ), the atoms regrouped (Region6fTPBcᵐ), the five moves (Region6fTPBm1–m5ᵐ). Used by the mirror of CR's Region6fT18 (`TailΘ₁₀ᵐ`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(PB'Θᵐ)** `cyclicShiftMirrorThetaPBpLHS` is the frame cell `cyclicShiftMirrorThetaPBpFrame` (pair 4 of the Θᵐ-half). -/
theorem thetaPBpLHSMirror_eq_frame (R R' S S' : B) : cyclicShiftMirrorThetaPBpLHS R R' S S' = cyclicShiftMirrorThetaPBpFrame R R' S S' := by
  ext
  rw [tpbMirror_openL, tpbMirror_openR, tpbMirror_c, tpbMirror_m1, tpbMirror_m2, tpbMirror_m3, tpbMirror_m4, tpbMirror_m5]

end BraidedMonoidalBicategory
end Cattrace
