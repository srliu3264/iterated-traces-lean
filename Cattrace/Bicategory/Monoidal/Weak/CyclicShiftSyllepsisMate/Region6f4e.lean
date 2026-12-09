import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4e2

/-!
# Region 6f₄e: `Λ_R = Six`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU3, 2026-12-02; Stage 3 M-half (A)). `lambdaR_eq_six`: the g'-half `Λ_R` of
`cyclicShiftMiddleM₁₆` is the six-move path `cyclicShiftSixV3` — `lambdaR_eq_nf` (Region6f4b₁₀) and the chain of the regions A0–A7 on the named
segments (`cyclicShiftLambdaRTop_hom_eq`, Region6f4d), framed by `Ff`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(A)** `Λ_R = Six` (CS's P0_M_A_REGIONS). -/
theorem lambdaR_eq_six (R R' S S' : B) : cyclicShiftLambdaR R R' S S' = cyclicShiftSixV3 R R' S S' := by
  rw [lambdaR_eq_nf]
  ext
  rw [lambdaRNF_hom_eq_segments, sixV3_hom_eq_segments, cyclicShiftLambdaRTop_hom_eq]

end BraidedMonoidalBicategory
end Cattrace
