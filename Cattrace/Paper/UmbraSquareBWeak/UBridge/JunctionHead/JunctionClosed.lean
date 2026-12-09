import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreClosed
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JunctionOfCoreAndRunitTensor
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefectClosed
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The junction square of the half-open necklace's tail, closed

Two theorems about a pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no
triangle 2-cell) in a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`; both proved, no `sorry` (SHEAF G4 hand
UJ, 2026-12-02). Write `R' = dR.dual`, `S' = dS.dual`.

* `tailJunctionPrime_of_runitTensor dR dS : BraidNatRunitTensorWeak R dR.dual → TailJunctionPrime dR dS`. The junction square
  `TailJunctionPrime dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`) says that the slide chain
  `tailSlidePrime dR dS` of the tail of the half-open necklace equals its frames chain `tailFramesPrime dR dS` (the mirror sink phase, the
  sinks past the block crossing, the inverse of the mirror cyclic-shift braid `cyclicShiftMirrorBraid S S' R R'`, the cell
  `cyclicShiftMirrorAsBraided S S' R R'`, the tensorator merging the pair braidings into the braided sinks, the lower sink phase at the
  braided events inverted). The ONE hypothesis is `BraidNatRunitTensorWeak R R'`
  (`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`): the pseudonaturality square of the braiding at the right unitor of its
  first variable, against the unit cell `u` at a tensor.
* `tailJunctionPrimeDefect dR dS : TailJunctionPrimeDefect dR dS`, with no hypothesis: the slide chain is the unit defect of the junction,
  `tailJunctionDefect dR dS`, followed by the frames chain
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells`). With the hypothesis of the first theorem the
  defect is the identity and the two statements agree.

Both theorems are generic in the pair of events. The rearrangement square that consumes the junction uses it at `(dR, dS)` and at
`(dS, dR)`; the exchanged order is the instance at `dS dR`, whose hypothesis is `BraidNatRunitTensorWeak S S'`. Two `example`s at the
end of the module check that the instances have the expected types.

## The proof

Each theorem is one application.

* The event-free core of the junction, `JPrimeCore R R' S S'` (four 0-cells; stated in
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`), is the theorem `jPrimeCore R R' S S'` of
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreClosed`.
* `tailJunctionPrime_of_core_of_runitTensor` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JunctionOfCoreAndRunitTensor`) derives the junction
  square from the core and the hypothesis: the four sink squares of the cut of the junction are theorems, and the hypothesis enters
  through one of them only, the sink square at `χ` (`sinkChiSquare`).
* `tailJunctionPrimeDefect_of_core` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefectClosed`) derives
  the square up to the unit defect from the core alone.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- **The junction square of the tail of the half-open necklace, from ONE hypothesis, `BraidNatRunitTensorWeak R R'`**: the
event-free core is a theorem (`jPrimeCore`), every sink square is a theorem; the hypothesis enters through `sinkChiSquare` only. -/
theorem tailJunctionPrime_of_runitTensor (hleaf : BraidNatRunitTensorWeak R dR.dual) : TailJunctionPrime dR dS :=
  tailJunctionPrime_of_core_of_runitTensor dR dS (jPrimeCore R dR.dual S dS.dual) hleaf

/-- **The junction square up to the unit defect — no hypothesis**: the slide chain of the junction is the unit defect of the
junction followed by the frames chain. -/
theorem tailJunctionPrimeDefect : TailJunctionPrimeDefect dR dS :=
  tailJunctionPrimeDefect_of_core dR dS (jPrimeCore R dR.dual S dS.dual)

/-- The exchanged order of the junction: the instance at `dS dR`, the leaf at `(S, S')`. -/
example (hleaf' : BraidNatRunitTensorWeak S dS.dual) : TailJunctionPrime dS dR :=
  tailJunctionPrime_of_runitTensor dS dR hleaf'

/-- The exchanged order of the variant up to the unit defect: the instance at `dS dR`. -/
example : TailJunctionPrimeDefect dS dR :=
  tailJunctionPrimeDefect dS dR

end ShadowEventsUpper

end Cattrace
