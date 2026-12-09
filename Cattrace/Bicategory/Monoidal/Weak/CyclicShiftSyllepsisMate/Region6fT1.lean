import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT13

/-!
# Region 6f, Θ-half, entry: `X_Θ = O₀Θ⁻¹ ≪≫ Θ-end ≪≫ O₅Θ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.C/D', the Θ-half of Region 6f; the analogue
of CS's `middleM_eq_chain`, Region6f2a). Region6f0 defines the Θ middle `cyclicShiftMiddleΘ = (cyclicShiftOpen₀Θ).symm ≪≫ cyclicShiftThetaStrand ≪≫ cyclicShiftOpen₅Θ`
with `Θ₃` itself; the Θ chain (Region6eT7–T13) gives `Θ₃ = Θ-end = cyclicShiftThetaStrand₃ = Θ_L'³₃ ≪≫ (Θ_R'³₃)⁻¹`.

* `middleΘ_eq_chain : cyclicShiftMiddleΘ = (cyclicShiftOpen₀Θ).symm ≪≫ cyclicShiftThetaStrand₃ ≪≫ cyclicShiftOpen₅Θ` (one `rw`).

From here every Θ-half module is `cyclicShiftMiddleΘ<k> : cyclicShiftOpenWord₀Θ ≅ cyclicShiftOpenWord₅Θ` (explicit) with `middleΘ_eq<k>`, exactly
the 6e discipline, towards `middleΘ_eq_canon : cyclicShiftDressing₀ ≪≫ cyclicShiftMiddleΘ ≪≫ (cyclicShiftDressing₅).symm = cyclicShiftMiddleCanon`
(§7.5.C): Stage 1 re-closes Θ's openings against `O₀Θ`/`O₅Θ` (B3/B4/B6/5r-L2 in place of M's B1/B2/B5/5r-L2; coherence and `Iso.hom_inv_id` only),
Stage 2 cancels the second-stage closings against the kits' openings, Stage 3 compares with `Reduce₀ ≪⊗≫ Reduce₅⁻¹` and absorbs `D₀`, `D₅`.

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6fT1.lean`): a transcription (`cyclicShiftMirrorMiddleΘ`, the mirror chain's end form).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `X_Θ = O₀Θ⁻¹ ≪≫ Θ-end ≪≫ O₅Θ` (the Θ chain of Region6eT7–T13). -/
theorem middleΘ_eq_chain (R R' S S' : B) :
    cyclicShiftMiddleΘ R R' S S' =
      (cyclicShiftOpen₀Θ R R' S S').symm ≪≫ cyclicShiftThetaStrand₃ R R' S S' ≪≫ cyclicShiftOpen₅Θ R R' S S' := by
  unfold cyclicShiftMiddleΘ
  rw [thetaStrand_eq₃]

end BraidedMonoidalBicategory
end Cattrace
