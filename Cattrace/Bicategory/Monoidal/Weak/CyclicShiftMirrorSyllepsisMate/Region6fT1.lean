import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT13

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, entry: `Xᵐ_Θ = O₀Θᵐ⁻¹ ≪≫ Θᵐ-end ≪≫ O₅Θᵐ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT1` (md5 958b7718; written by hand, one declaration). The mirror Region6f0 (SU2) defines
the Θᵐ middle `cyclicShiftMirrorMiddleΘ = (cyclicShiftMirrorOpen₀Θ).symm ≪≫ cyclicShiftMirrorThetaStrand ≪≫ cyclicShiftMirrorOpen₅Θ` with `Θᵐ₃` itself; the mirror
Θ chain (Regions 6eT7–T13) gives `Θᵐ₃ = Θᵐ-end = cyclicShiftMirrorThetaStrand₃ = Θᵐ_L'³₃ ≪≫ (Θᵐ_R'³₃)⁻¹`.

* `middleThetaMirror_eq_chain : cyclicShiftMirrorMiddleΘ = (cyclicShiftMirrorOpen₀Θ).symm ≪≫ cyclicShiftMirrorThetaStrand₃ ≪≫ cyclicShiftMirrorOpen₅Θ` (one `rw`).

Dictionary of this module: a transcription (`cyclicShiftMirrorMiddleΘ`, the mirror openings `cyclicShiftMirrorOpen₀Θ`/`cyclicShiftMirrorOpen₅Θ` of the mirror
Region5a, the mirror chain's end form `cyclicShiftMirrorThetaStrand₃`, `thetaMirrorStrand_eq₃` for `thetaStrand_eq₃`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Xᵐ_Θ = O₀Θᵐ⁻¹ ≪≫ Θᵐ-end ≪≫ O₅Θᵐ` (the mirror Θ chain of Regions 6eT7–T13). -/
theorem middleThetaMirror_eq_chain (R R' S S' : B) :
    cyclicShiftMirrorMiddleΘ R R' S S' =
      (cyclicShiftMirrorOpen₀Θ R R' S S').symm ≪≫ cyclicShiftMirrorThetaStrand₃ R R' S S' ≪≫ cyclicShiftMirrorOpen₅Θ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ
  rw [thetaMirrorStrand_eq₃]

end BraidedMonoidalBicategory
end Cattrace
