import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT11
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT12

/-!
# Region 6e₁₃ of the lower mate identity (Θ side): `Θ₃ = Θ₃'³` — the Θ side in its END FORM

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.4a, the combined step after 6e₁₁ and 6e₁₂).
The two halves of `Θ₃ = cyclicShiftThetaStrand = Θ_L'³ ≪≫ (Θ_R'³)⁻¹` (Region7a) have been moved three times each: `Θ_L'³ = Θ_L'³₁` (6e₇, `f'` in node F's
HalfL form) `= Θ_L'³₂` (6e₁₀, `P'` opened in node G″'s framing) `= Θ_L'³₃` (6e₁₁, the slide L4 at strand level); `Θ_R'³ = Θ_R'³₁` (6e₈, `P` in node G″'s
framing) `= Θ_R'³₂` (6e₉, `g'` in node F's HalfL form) `= Θ_R'³₃` (6e₁₂, SU2: the slide R6 at strand level).

* `cyclicShiftThetaStrand₃ R R' S S' := cyclicShiftThetaLStrand₃ R R' S S' ≪≫ (cyclicShiftThetaRStrand₃ R R' S S').symm` — Θ's end form, which 6f
  compares with M's;
* `thetaStrand_eq₃ : cyclicShiftThetaStrand = cyclicShiftThetaStrand₃` (the six half equations by `rw`).

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT13.lean`): a transcription of the six mirror half equations.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ₃'³ = Θ_L'³₃ ≪≫ (Θ_R'³₃)⁻¹`: the Θ side in its end form. -/
def cyclicShiftThetaStrand₃ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  cyclicShiftThetaLStrand₃ R R' S S' ≪≫ (cyclicShiftThetaRStrand₃ R R' S S').symm

/-- `Θ₃ = Θ₃'³` (the three moves on each half). -/
theorem thetaStrand_eq₃ (R R' S S' : B) :
    cyclicShiftThetaStrand R R' S S' = cyclicShiftThetaStrand₃ R R' S S' := by
  unfold cyclicShiftThetaStrand cyclicShiftThetaStrand₃
  rw [thetaLStrand_eq₁, thetaLStrand_eq₂, thetaLStrand_eq₃, thetaRStrand_eq₁, thetaRStrand_eq₂, thetaRStrand_eq₃]

end BraidedMonoidalBicategory
end Cattrace
