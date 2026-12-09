import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.AbsorbSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.KappaLowerRegroup
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.LeftRegroup
import Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The head square from four block squares and the source pass

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand UM, 2026-12-02), for raw upper events `dR`, `dS` and boxes `M : R ⟶ S`,
`N : S ⟶ R`. The head square — marked (HEAD′) in the declaration docstrings — is the proposition
`ShadowEventsUpper.KappaHeadSquarePrime dR dS M N` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Reduction`.
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut` derives it from seven block squares and the source pass; three of the seven
are proved in modules this one imports, and the theorems here discharge them:

* `kappaHeadLeftSide_of_two` — the transport square `HeadTransportSquare dR dS M N`, marked (LA), and the square of the mirror
  source cells `HeadSourceCellsMirrorSquare dR dS M N`, marked (LB), give the left side square `KappaHeadLeftSide dR dS M N`;
* `kappaHeadRightSide_of_two` — the zigzag square `HeadZigzagSquare dR dS M N`, marked (RA), and the square of the lower source cells
  `HeadSourceCellsLowerSquare dR dS M N`, marked (RB), give the right side square `KappaHeadRightSide dR dS M N`;
* `kappaHeadSquarePrime_of_four` — the four block squares and the source pass
  `SourcePassSquare (headSrc dR M) (headSrc dS N)`, marked (H5), give `KappaHeadSquarePrime dR dS M N`.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`, and the theorems bind it.

**Proof.** `kappaHeadLeftSide_of_blocks` and `kappaHeadRightSide_of_blocks` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`, with the three proved block squares as arguments: the regrouping of the
left side `headLeftRegroup` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.LeftRegroup`), the absorption square
`headAbsorbSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.AbsorbSquare`) and the regrouping of the lower opening
`ShadowEvents.kappaLowerRegroup` at the braided events (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.KappaLowerRegroup`); then
`kappaHeadSquarePrime_of_sides` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Frame`.

**Source.** No document states them; the block squares are a cut of the head square made in this formalization.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The LEFT side square of (HEAD′) from the transport square (LA) and the square of the mirror source cells (LB). -/
theorem kappaHeadLeftSide_of_two (hA : HeadTransportSquare dR dS M N) (hB : HeadSourceCellsMirrorSquare dR dS M N) :
    KappaHeadLeftSide dR dS M N :=
  kappaHeadLeftSide_of_blocks dR dS M N (headLeftRegroup dR dS M N) hA hB (headAbsorbSquare dR dS M N)

/-- The RIGHT side square of (HEAD′) from the zigzag square (RA) and the square of the lower source cells (RB). -/
theorem kappaHeadRightSide_of_two (hRA : HeadZigzagSquare dR dS M N) (hRB : HeadSourceCellsLowerSquare dR dS M N) :
    KappaHeadRightSide dR dS M N :=
  kappaHeadRightSide_of_blocks dR dS M N (ShadowEvents.kappaLowerRegroup dR.braided dS.braided M N) hRA hRB

/-- **(HEAD′) from the four block squares (LA), (LB), (RA), (RB) and the source pass (H5).** -/
theorem kappaHeadSquarePrime_of_four (hA : HeadTransportSquare dR dS M N) (hB : HeadSourceCellsMirrorSquare dR dS M N)
    (hRA : HeadZigzagSquare dR dS M N) (hRB : HeadSourceCellsLowerSquare dR dS M N)
    (h5 : SourcePassSquare (headSrc dR M) (headSrc dS N)) : KappaHeadSquarePrime dR dS M N :=
  kappaHeadSquarePrime_of_sides dR dS M N (kappaHeadLeftSide_of_two dR dS M N hA hB)
    (kappaHeadRightSide_of_two dR dS M N hRA hRB) h5

end ShadowEventsUpper

end Cattrace
