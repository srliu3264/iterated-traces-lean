import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.PsiEqXi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThetaLPsi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.JHeadFrameSquare
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The top square of the junction's head core, closed

One theorem on four free 0-cells `R R' S S'` of a weak symmetric monoidal bicategory, `[SymmetricMonoidalBicategoryWeak B]` — no event,
no 1-cell parameter; proved, no `sorry` (proved by SHEAF G4 hand UK, 2026-12-02):

`jHeadTopSquare R R' S S' : JHeadTopSquare R R' S S'`

The proposition is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThreeBlockXiAssocCut`): the left side of the head core of the junction square, seen
from the common source of its two block cells (`leftXi R R' S S'`), is the upper route `xiAssocTop R' S S' R` of the associativity
square of the three-block braiding cell (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs`) followed by the frame
`xiTgtFrame R R' S S'`.

**The class.** Typed over and binds `SymmetricMonoidalBicategoryWeak`, the class of the proposition.

**Proof.** One application of `jHeadTopSquare_of_parts`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.TopSquare.Parts`) to its three parts, all theorems; with `V = S ⊗ S'` and
`Z = R' ⊗ S`:
* `psiEqXi R' V R` and `psiEqXi Z S' R` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.PsiEqXi`): the block cell
  `psiCell X V Z` is the three-block braiding cell `threeBlockXiIso Z X V`;
* `thetaL_eq_psi R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ThetaLPsi`): the left half
  `cyclicShiftMirrorBraidL S S' R R'` of the mirror cyclic-shift braid is the block cell `psiCell Z S' R` between its frames;
* `jHeadFrameSquare R R' S S'` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.JHeadFrameSquare`): the frame junction.

**Source.** No document states it; it is one of the three squares into which the head core of the junction is cut along the
associativity of the three-block braiding cell, a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The top square of the junction's head core**: the left side of the head core seen from the common source of the two block cells
is the upper route `xiAssocTop R' S S' R` of the associativity square of the three-block cell followed by `xiTgtFrame`. -/
theorem jHeadTopSquare (R R' S S' : B) : JHeadTopSquare R R' S S' :=
  jHeadTopSquare_of_parts (psiEqXi R' (S ⊗ S') R) (psiEqXi (R' ⊗ S) S' R) (thetaL_eq_psi R R' S S') (jHeadFrameSquare R R' S S')

end BraidedMonoidalBicategory

end Cattrace
