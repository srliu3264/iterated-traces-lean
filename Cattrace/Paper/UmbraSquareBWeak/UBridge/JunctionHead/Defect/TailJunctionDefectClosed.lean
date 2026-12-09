import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefect
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagon
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideTheta
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideSinkAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The junction square up to the unit defect, from its event-free core alone

Two theorems about a pair of raw upper events `dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (arbitrary 1-cells: no datum, no
triangle 2-cell) in a weak symmetric monoidal bicategory, typed over `[SymmetricMonoidalBicategoryWeak B]`, the class they bind;
proved, no `sorry` (proved by SHEAF G4 hand UV, 2026-12-02). Write `R' = dR.dual`, `S' = dS.dual`, `e_R = dR.ev`, `e_S = dS.ev`.

`tailJunctionPrimeDefect_of_core dR dS : JPrimeCore R R' S S' → TailJunctionPrimeDefect dR dS`

The junction square up to the unit defect (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.JunctionDefectCells`: the
slide chain `tailSlidePrime dR dS` is the unit defect `tailJunctionDefect dR dS` followed by the frames chain `tailFramesPrime dR dS`)
from ONE hypothesis, the event-free core of the junction, `JPrimeCore R R' S S'` (four 0-cells;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`). No hypothesis about the braiding at the unit object is needed.

**Proof.** One application: `tailJunctionPrime_defect`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.Defect.TailJunctionDefect`) at the three proved sink squares
* `sinkPentagonSquare dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkPentagon`),
* `slideThetaSquare dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideTheta`),
* `sinkBackSquare dR dS` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack`).
The fourth sink square, the one at `χ`, enters inside `tailJunctionPrime_defect` in its form up to the defect, the theorem
`sinkChiSquare_defect`.

The theorem is generic in the pair of events. The exchanged order is the instance
`tailJunctionPrimeDefect_of_core dS dR : JPrimeCore S S' R R' → TailJunctionPrimeDefect dS dR`, whose defect `tailJunctionDefect dS dR`
is built from the cell `sinkChiUnitDefect S S'`.

`tailJunctionPrimeUpTo_of_core dR dS δ : JPrimeCore R R' S S' → SinkChiSquareUpTo δ⁻¹ e_S e_R → TailJunctionPrimeUpTo dR dS δ` is the same
for an arbitrary automorphism `δ` of the letter `L_R ⊗ U_{R'}` for which the sink square at `χ` holds up to `δ⁻¹` (`tailJunctionPrime_upTo`
at the same three squares), for an assembly that is abstract in `δ`.

**Source.** No document states it. The junction square is a step of the direct route for the weak big square; with this theorem the
junction square up to its unit defect rests on the event-free core alone.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S)

/-- **The junction square up to `δ`, from the event-free core and the sink square at `χ` up to `δ⁻¹`**: the other three sink squares are theorems. -/
theorem tailJunctionPrimeUpTo_of_core (δ : lunit R ⊗ₘ 𝟙 dR.dual ≅ lunit R ⊗ₘ 𝟙 dR.dual)
    (hC : JPrimeCore R dR.dual S dS.dual) (hχ : SinkChiSquareUpTo δ.symm dS.ev dR.ev) :
    TailJunctionPrimeUpTo dR dS δ :=
  tailJunctionPrime_upTo dR dS δ hC (sinkPentagonSquare dR dS) hχ (slideThetaSquare dR dS) (sinkBackSquare dR dS)

/-- **The junction square up to the unit defect, from the event-free core ALONE — `BraidNatRunitTensorWeak R R'` is not needed.** The
slide chain of the junction is the unit defect of the junction followed by the frames chain; every sink square is a theorem. -/
theorem tailJunctionPrimeDefect_of_core (hC : JPrimeCore R dR.dual S dS.dual) : TailJunctionPrimeDefect dR dS :=
  tailJunctionPrime_defect dR dS hC (sinkPentagonSquare dR dS) (slideThetaSquare dR dS) (sinkBackSquare dR dS)

end ShadowEventsUpper

end Cattrace
