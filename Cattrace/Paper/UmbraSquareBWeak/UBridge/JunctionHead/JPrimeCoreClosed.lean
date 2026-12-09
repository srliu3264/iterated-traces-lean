import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.HeadCoreClosed
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The event-free core of the junction square, closed

Two theorems on four free 0-cells `R R' S S'` of a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]` — no
event, no 1-cell parameter, no hypothesis; both proved, no `sorry` (SHEAF G4 hand UJ, 2026-12-02):

* `jPrimeHeadCore R R' S S' : JPrimeHeadCore R R' S S'` — the head core of the junction;
* `jPrimeCore R R' S S' : JPrimeCore R R' S S'` — the event-free core of the junction: behind `b_{R'⊗S,S'⊗R}`, the inverse of the mirror
  cyclic-shift braid `cyclicShiftMirrorBraid S S' R R'` followed by `cyclicShiftMirrorAsBraided S S' R R'` equals the slide core
  `slideCore R R' S S'`.

The propositions are stated in `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore` (`JPrimeCore`) and
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.JPrimeCoreParts` (`JPrimeHeadCore`, and the block square `JPrimeBlockSquare`
with which it makes up the core).

## The proof

`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.HeadCoreClosed` proves both statements from ONE hypothesis, the equation
`xiAssocTop R' S S' R = xiAssocBot R' S S' R` of the two routes of the associativity square of the three-block braiding cell
(`jPrimeHeadCore_of_threeBlockXiAssoc`, `jPrimeCore_of_threeBlockXiAssoc`). That equation is the theorem `threeBlockXi_assoc R' S S' R` of
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc` (the two routes are defined in
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs`). Each theorem here is that citation.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The head core of the junction square**, by citation of `threeBlockXi_assoc R' S S' R`. -/
theorem jPrimeHeadCore (R R' S S' : B) : JPrimeHeadCore R R' S S' :=
  jPrimeHeadCore_of_threeBlockXiAssoc (threeBlockXi_assoc R' S S' R)

/-- **The event-free core of the junction square**: the block square (`jPrimeBlockSquare`) and the head core, by citation of
`threeBlockXi_assoc R' S S' R`. -/
theorem jPrimeCore (R R' S S' : B) : JPrimeCore R R' S S' :=
  jPrimeCore_of_threeBlockXiAssoc (threeBlockXi_assoc R' S S' R)

end BraidedMonoidalBicategory

end Cattrace
