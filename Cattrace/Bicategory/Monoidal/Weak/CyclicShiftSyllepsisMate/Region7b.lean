import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT22

/-!
# Region 7b of the lower mate identity: (γ) — the two strand-level normal forms agree

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; DESIGN57.md §7.4, §7.5.C). `cyclicShiftStrand_eq :
cyclicShiftMateStrand R R' S S' = cyclicShiftThetaStrand R R' S S'` (stated in Region7a until this module; the definitions stay there) by
`cyclicShiftStrand_eq_of_middles` (Region6f₀): both middles between the fully opened words are `Reduce₀ ≪≫ Reduce₅⁻¹` — `middleM_eq_canon`
(Region6f₆) and CR's `middleΘ_eq_canon` (Region6fT22). With `vmate_cyclicShiftBraid_eq_strand` (Region7a) and `cyclicShiftBraid_eq_strand`
(Region6d) this is the node's mate identity `cyclicShiftBraid_swap_eq_vmate` (its statement module).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (γ): the two strand-level normal forms agree. Both middles are the canonical reduction of `Word₀` followed by the inverse of that of `Word₅`. -/
theorem cyclicShiftStrand_eq (R R' S S' : B) :
    cyclicShiftMateStrand R R' S S' = cyclicShiftThetaStrand R R' S S' :=
  cyclicShiftStrand_eq_of_middles R R' S S' ((middleM_eq_canon R R' S S').trans (middleΘ_eq_canon R R' S S').symm)

end BraidedMonoidalBicategory
end Cattrace
