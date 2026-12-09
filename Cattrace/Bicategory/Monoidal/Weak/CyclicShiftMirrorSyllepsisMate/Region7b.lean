import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f6
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT22

/-!
# Region 7b of the MIRROR mate identity: (γᵐ) — the two strand-level normal forms agree

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB4, successor of BB3 on the M half, 2026-12-02): the mirror of CS2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7b`. `cyclicShiftMirrorStrand_eq : cyclicShiftMirrorMateStrand R R' S S' =
cyclicShiftMirrorThetaStrand R R' S S'` (stated in Region7aᵐ until this module; the definitions stay there) by
`cyclicShiftMirrorStrand_eq_of_middles` (Region6f0ᵐ): both middles between the fully opened words are `Reduceᵐ₀ ≪≫ (Reduceᵐ₅)⁻¹` —
`middleMMirror_eq_canon` (Region6f6ᵐ) and BB2's `middleThetaMirror_eq_canon` (Region6fT22ᵐ). With `vmate_cyclicShiftMirrorBraid_eq_strand`
(Region7aᵐ) and `cyclicShiftMirrorBraid_eq_strand` (Region6dᵐ) this is the mirror node's mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`
(its statement module).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- (γᵐ): the two strand-level normal forms of the mirror agree. Both middles are the canonical reduction of `Wordᵐ₀` followed by the inverse of
that of `Wordᵐ₅` (the mirror of `cyclicShiftStrand_eq`). -/
theorem cyclicShiftMirrorStrand_eq (R R' S S' : B) :
    cyclicShiftMirrorMateStrand R R' S S' = cyclicShiftMirrorThetaStrand R R' S S' :=
  cyclicShiftMirrorStrand_eq_of_middles R R' S S' ((middleMMirror_eq_canon R R' S S').trans (middleThetaMirror_eq_canon R R' S S').symm)

end BraidedMonoidalBicategory
end Cattrace
