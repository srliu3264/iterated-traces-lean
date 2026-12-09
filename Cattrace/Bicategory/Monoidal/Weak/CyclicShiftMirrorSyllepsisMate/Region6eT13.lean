import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT11
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT12

/-!
# Region 6e₁₃ of the MIRROR mate identity (Θ side): `Θᵐ₃ = Θᵐ₃'³` — the Θᵐ side in its END FORM

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT13` (md5 69cccc19; written by hand, two declarations). The two halves of
`Θᵐ₃ = cyclicShiftMirrorThetaStrand = Θᵐ_L'³ ≪≫ (Θᵐ_R'³)⁻¹` (the mirror Region7a) have been moved three times each: `Θᵐ_L'³ = Θᵐ_L'³₁` (6e₇ᵐ, `f'ᵐ` in node F's
HalfR form) `= Θᵐ_L'³₂` (6e₁₀ᵐ, `P'ᵐ` opened in node G's framing) `= Θᵐ_L'³₃` (6e₁₁ᵐ, the slide L4 at strand level); `Θᵐ_R'³ = Θᵐ_R'³₁` (6e₈ᵐ, `Pᵐ` in node G's
framing) `= Θᵐ_R'³₂` (6e₉ᵐ, `g'ᵐ` in node F's HalfR form) `= Θᵐ_R'³₃` (6e₁₂ᵐ, the slide S6 at strand level).

* `cyclicShiftMirrorThetaStrand₃ R R' S S' := cyclicShiftMirrorThetaLStrand₃ R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm` — Θᵐ's end form,
  which the mirror of 6f compares with Mᵐ's;
* `thetaMirrorStrand_eq₃ : cyclicShiftMirrorThetaStrand = cyclicShiftMirrorThetaStrand₃` (the six mirror half equations by `rw`).

Dictionary of this module: a transcription (the six mirror half equations `thetaLMirrorStrand_eq₁/₂/₃`, `thetaRMirrorStrand_eq₁/₂/₃` for CR's
`thetaLStrand_eq₁/₂/₃`, `thetaRStrand_eq₁/₂/₃`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ₃'³ = Θᵐ_L'³₃ ≪≫ (Θᵐ_R'³₃)⁻¹`: the Θᵐ side in its end form. -/
def cyclicShiftMirrorThetaStrand₃ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  cyclicShiftMirrorThetaLStrand₃ R R' S S' ≪≫ (cyclicShiftMirrorThetaRStrand₃ R R' S S').symm

/-- `Θᵐ₃ = Θᵐ₃'³` (the three moves on each half). -/
theorem thetaMirrorStrand_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaStrand R R' S S' = cyclicShiftMirrorThetaStrand₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaStrand cyclicShiftMirrorThetaStrand₃
  rw [thetaLMirrorStrand_eq₁, thetaLMirrorStrand_eq₂, thetaLMirrorStrand_eq₃, thetaRMirrorStrand_eq₁, thetaRMirrorStrand_eq₂,
    thetaRMirrorStrand_eq₃]

end BraidedMonoidalBicategory
end Cattrace
