import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e4

/-!
# Region 6f₂a: the M-half, entry — `X_M` through the lower chain

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). `cyclicShiftMiddleM = O₀⁻¹ ≪≫ M₃ ≪≫ O₅`
(Region6f0); the lower chain `M₃ = M₄ = … = M₁₂` (Regions 6e1, 6e2, 6e5, 6e6, 6e3, 6e6z, 6e4) puts `M₁₂ = cyclicShiftMateStrand₉` in its place.
`middleM_eq_chain` is the starting point of the M-half `middleM_eq_canon` (§7.5.C). Mirror (BB): the same `rw` chain with the mirror names.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `X_M = O₀⁻¹ ≪≫ M₁₂ ≪≫ O₅`: the middle through the lower chain. -/
theorem middleM_eq_chain (R R' S S' : B) :
    cyclicShiftMiddleM R R' S S' =
      (cyclicShiftOpen₀ R R' S S').symm ≪≫ cyclicShiftMateStrand₉ R R' S S' ≪≫ cyclicShiftOpen₅ R R' S S' := by
  unfold cyclicShiftMiddleM
  rw [mateStrand_eq₁, mateStrand_eq₂, mateStrand_eq₃, mateStrand_eq₄, mateStrand_eq₅, mateStrand_eq₆, mateStrand_eq₇, mateStrand_eq₈,
    mateStrand_eq₉]

end BraidedMonoidalBicategory
end Cattrace
