import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27p
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT21
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT18

/-!
# Region 6f, Θ-half, Stage 3, part 22 — `middleΘ_eq_canon`: the Θ-half of (γ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; CS's DESIGN57.md §7.5.C, §7.6.P0). The Θ-half goal
`D₀ ≪≫ X_Θ ≪≫ D₅⁻¹ = Reduce₀ ≪≫ Reduce₅⁻¹` (`X_Θ = cyclicShiftMiddleΘ`, the Θ middle between the fully opened words; `D₀`, `D₅` the
dressings of Region5c; `Reduce₀`, `Reduce₅` the canonical reductions of `Word₀`, `Word₅` to the minimal word, Region6f1b/1c) follows from
its two halves by `middleΘ_eq_canon_of_halves'` (Region6fT18):

* (Θ-head) `thetaHead_eq_reduce₀ : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Reduce₀` (Region6fT27p; regions H1–H8 of `CR_cs/P0_THETA_REGIONS.md`,
  Region6fT20a–y, T23–T27);
* (Θ-tail) `thetaTail_eq_reduce₅ : D₅ ≪≫ TailΘ₁₀⁻¹ ≪≫ Ω = Reduce₅` (Region6fT21, G3 hand TT), used inverted:
  `Ω⁻¹ ≪≫ TailΘ₁₀ ≪≫ D₅⁻¹ = Reduce₅⁻¹` (`Iso.trans_symm`, `Iso.symm_symm_eq`, `Iso.trans_assoc`).

No 2-cell computation here.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The Θ-half of (γ)** (DESIGN57 §7.5.C): `D₀ ≪≫ X_Θ ≪≫ D₅⁻¹ = Reduce₀ ≪≫ Reduce₅⁻¹` — the Θ middle between the opened words, dressed, is the
canonical reduction of `Word₀` to the minimal word followed by the inverse of that of `Word₅`. From (Θ-head) `thetaHead_eq_reduce₀` and
(Θ-tail) `thetaTail_eq_reduce₅` (inverted) by `middleΘ_eq_canon_of_halves'`. -/
theorem middleΘ_eq_canon (R R' S S' : B) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleΘ R R' S S' ≪≫ (cyclicShiftDressing₅ R R' S S').symm =
      cyclicShiftReduce₀ R R' S S' ≪≫ (cyclicShiftReduce₅ R R' S S').symm := by
  refine middleΘ_eq_canon_of_halves' R R' S S' (thetaHead_eq_reduce₀ R R' S S') ?_
  have h := congrArg Iso.symm (thetaTail_eq_reduce₅ R R' S S')
  simpa only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc] using h

end BraidedMonoidalBicategory
end Cattrace
