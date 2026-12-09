import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagon
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Closed
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideTheta
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The junction square from its event-free core, the four sink squares proved

One theorem about a pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no
triangle 2-cell) in a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]`; proved, no `sorry` (SHEAF G4 hand UJ,
2026-12-02). Write `R' = dR.dual`, `S' = dS.dual`.

`tailJunctionPrime_of_core_of_runitTensor dR dS : JPrimeCore R R' S S' → BraidNatRunitTensorWeak R R' → TailJunctionPrime dR dS`

The junction square `TailJunctionPrime dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`: the slide chain of the tail
of the half-open necklace equals its frames chain) from two hypotheses: the event-free core of the junction, `JPrimeCore R R' S S'`
(four 0-cells; `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`), and `BraidNatRunitTensorWeak R R'`, the
pseudonaturality square of the braiding at the right unitor of its first variable against the unit cell `u` at a tensor
(`Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitorTensor`). The theorem is generic in the pair of events; the exchanged order is
the instance at `dS dR` (core at `(S, S', R, R')`, second hypothesis at `(S, S')`).

## The proof

`tailJunctionPrime_of_squares` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly`) cuts the junction square
into the core and four sink squares. The four are theorems:

* `sinkPentagonSquare dR dS : SinkPentagonSquare dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagon`): the head
  of the frames chain is the first step of the slide chain followed by the sink carried over the block;
* `sinkChiSquare dS.ev dR.ev : BraidNatRunitTensorWeak R R' → SinkChiSquare dS.ev dR.ev`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Closed`): the sink square at `χ`, the only place where the second
  hypothesis enters;
* `slideThetaSquare dR dS : SlideThetaSquare dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideTheta`);
* `sinkBackSquare dR dS : SinkBackSquare dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack`): the tail of the
  frames chain.

The same cut with the sink square at `χ` taken up to the unit defect, and hence without the second hypothesis, is
`tailJunctionPrimeDefect_of_core` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefectClosed`); with the
second hypothesis the two statements are equivalent (`tailJunctionPrimeDefect_iff_of_runitTensor`,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefect`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- **The junction square from its event-free core and `BraidNatRunitTensorWeak R R'`**: every sink square is a theorem; the second
hypothesis enters through `sinkChiSquare` only. -/
theorem tailJunctionPrime_of_core_of_runitTensor (hC : JPrimeCore R dR.dual S dS.dual)
    (hleaf : BraidNatRunitTensorWeak R dR.dual) : TailJunctionPrime dR dS :=
  tailJunctionPrime_of_squares dR dS hC (sinkPentagonSquare dR dS) (sinkChiSquare dS.ev dR.ev hleaf)
    (slideThetaSquare dR dS) (sinkBackSquare dR dS)

end ShadowEventsUpper

end Cattrace
