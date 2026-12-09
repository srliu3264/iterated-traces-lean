import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.TopFrame
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.ChainBridge
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockSquareProof
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The event-free core of the junction square from the associativity of the three-block braiding cell

Four theorems on four free 0-cells `R R' S S'` of a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]` — no
event, no 1-cell parameter; all proved, no `sorry` (the closing lines were written by SHEAF G4 hand UK and compiled by hand UJ,
2026-12-02):

* `jHeadBottomBottomFrame R R' S S' : JHeadBottomBottomFrame R R' S S'` — the bottom frame of the bottom square of the junction's head core;
* `jHeadBottomSquare R R' S S' : JHeadBottomSquare R R' S S'` — the bottom square of the head core;
* `jPrimeHeadCore_of_threeBlockXiAssoc : xiAssocTop R' S S' R = xiAssocBot R' S S' R → JPrimeHeadCore R R' S S'` — the head core;
* `jPrimeCore_of_threeBlockXiAssoc : xiAssocTop R' S S' R = xiAssocBot R' S S' R → JPrimeCore R R' S S'` — the event-free core of the junction.

The ONE hypothesis of the last two is the equation of the two routes of the associativity square of the three-block braiding cell at
`(R', S, S', R)` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs`), the statement of `threeBlockXi_assoc R' S S' R`. It is
kept as a hypothesis here so that this module does not depend on that theorem's module;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreClosed` discharges it.

## The proof: every brick is a theorem

Each theorem is one application of a cut to proved bricks.

* The head core is cut into three squares by `jPrimeHeadCore_of_squares`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`): the top square, the associativity equation above, the
  bottom square. The top square is `jHeadTopSquare`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare`).
* The bottom square is cut into three bricks by `jHeadBottomSquare_of_bricks`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Assembly`, which cites the back peel of the three-block cell):
  `zbThetaSnkRightSplit` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit`), the top frame
  `jHeadBottomTopFrame` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.TopFrame`), and the bottom frame.
* The bottom frame is the flat chain equality `jHeadBottomFrame_chain_eq`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Chain`: nine left segments against four right segments of
  the flat chains of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.Cells`) carried to the proposition by the
  bridge `jHeadBottomBottomFrame_of_chain` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomFrame.ChainBridge`).
* The core is the block square `jPrimeBlockSquare`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeBlockSquareProof`) and the head core, by `jPrimeCore_of_parts`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The bottom frame of the bottom square of the junction's head core**: the flat chain equality `jHeadBottomFrame_chain_eq`
through the bridge `jHeadBottomBottomFrame_of_chain`. -/
theorem jHeadBottomBottomFrame (R R' S S' : B) : JHeadBottomBottomFrame R R' S S' :=
  jHeadBottomBottomFrame_of_chain (jHeadBottomFrame_chain_eq R R' S S')

/-- **The bottom square of the junction's head core**: the three bricks, with the back peel of the three-block cell cited inside
`jHeadBottomSquare_of_bricks`. -/
theorem jHeadBottomSquare (R R' S S' : B) : JHeadBottomSquare R R' S S' :=
  jHeadBottomSquare_of_bricks (zbThetaSnkRightSplit R R' S S') (jHeadBottomTopFrame R R' S S') (jHeadBottomBottomFrame R R' S S')

/-- **The head core of the junction square from the associativity of the three-block braiding cell alone**: ONE hypothesis, the
statement of `threeBlockXi_assoc` at `(R', S, S', R)`. -/
theorem jPrimeHeadCore_of_threeBlockXiAssoc {R R' S S' : B} (hΞ : xiAssocTop R' S S' R = xiAssocBot R' S S' R) : JPrimeHeadCore R R' S S' :=
  jPrimeHeadCore_of_squares (jHeadTopSquare R R' S S') hΞ (jHeadBottomSquare R R' S S')

/-- **The event-free core of the junction square from the associativity of the three-block braiding cell alone**: the block square
(`jPrimeBlockSquare`) and the head core; ONE hypothesis, the statement of `threeBlockXi_assoc` at `(R', S, S', R)`. -/
theorem jPrimeCore_of_threeBlockXiAssoc {R R' S S' : B} (hΞ : xiAssocTop R' S S' R = xiAssocBot R' S S' R) : JPrimeCore R R' S S' :=
  jPrimeCore_of_parts (jPrimeBlockSquare R R' S S') (jPrimeHeadCore_of_threeBlockXiAssoc hΞ)

end BraidedMonoidalBicategory

end Cattrace
