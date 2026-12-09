import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a0H1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fD

/-!
# Region 6f₅a₀/P1: the path `P1` of the (B) derivation

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.6.P0 M-(B), P0_M_B_REGIONS.md, P0_M_B_PATHS.md).
`P1` is block B0's output: the head `cyclicShiftBHead₁ : Word₀ ≅ Word₅` (Region6f5a0H1) followed by RB's canonical form `cyclicShiftRedWord₅` of
`Reduce₅` (Region6f4fD, `reduce₅_eq_red`). Block B0 (Region6f5b) proves `NF(P') ≪≫ cyclicShiftSixV3 = cyclicShiftBHead₁`; block B1.1–B1.3
(Region6f5c) starts from `cyclicShiftBPath₁`. Mirror (BB): the mirror head and the mirror of `cyclicShiftRedWord₅`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `P1 = Head₁ ⊙ Red(Word₅)`: `Word₀ ≅ MinWord`. -/
def cyclicShiftBPath₁ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftMinWord R R' S S' :=
  cyclicShiftBHead₁ R R' S S' ≪≫ cyclicShiftRedWord₅ R R' S S'

end BraidedMonoidalBicategory
end Cattrace
