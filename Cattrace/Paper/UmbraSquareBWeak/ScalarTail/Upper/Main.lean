import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Transport
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaOuter
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHead
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.MergeSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SplitSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.BoxSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.AssocSquare
import Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The scalar-head square of the upper rotation

Two theorems (proved by SHEAF G4 hands N3B, N3C, N3D, 2026-12-02), binding `SymmetricMonoidalBicategoryWeak`. The data are raw events
`dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`: a 0-cell, a source `C'`, a
sink `E'`, no triangle 2-cell), a scalar `s : I ⟶ I` and 1-cells `M : R ⟶ S`, `N : S ⟶ R`.

* `scalarHeadSquare : ScalarHeadSquare dR dS s M N` — no hypothesis. The proposition is `ShadowEventsUpper.ScalarHeadSquare` of
  `Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar`:

  `(gammaUpper (dR.withSource (s ≫ C'_R)) dS M N).hom ≫ (scUp C'_S E'_S C'_R E'_R s N M).hom = (dR.shHeadIso s (M ≫ (T°_S ≫ N))).hom ≫ s ◁ (gammaUpper dR dS M N).hom`

  — the upper rotation `gammaUpper` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) at a source headed by the scalar, followed by
  the extraction `scUp` of the scalar from the target word (`Cattrace.Bicategory.Monoidal.ScalarBox`), is the re-bracketing
  `shHeadIso` (`Cattrace.Paper.UmbraSquareBWeak.RightHalf`) followed by `s ◁` the rotation.
* `scalarHeadSquare_of` — the same from five hypotheses: `SigmaMirrorHeadSquare dR dS s M N`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Stage`) and the four squares `ScalarHeadMergeSquare`, `ScalarHeadAssocSquare`,
  `ScalarHeadBoxSquare`, `ScalarHeadSplitSquare` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaInner` at the two data
  exchanged.

**The proof.** The ladder of `…ScalarTail.Upper.Stage` (N3° in G4's cut, with its squares (T), (A°), (B°), (C°), (D°)):
`scalarHead_of` applied to
* (A°) `kappaMirror_outerHead` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.KappaOuter`),
* (B°) `sigmaMirrorHeadSquare` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.SigmaHead`),
* (C°) `kappaMirrorInnerHeadSquare_of` (`…ScalarTail.Upper.KappaInner`) from its four squares: `scalarHeadMergeSquare`
  (`…ScalarTail.Upper.MergeSquare`), `scalarHeadAssocSquare` (`…ScalarTail.Upper.AssocSquare`), `scalarHeadBoxSquare`
  (`…ScalarTail.Upper.BoxSquare`), `scalarHeadSplitSquare` (`…ScalarTail.Upper.SplitSquare`),
* (D°) `transportScUpSquare` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Upper.Transport`).

The conclusion of `scalarHead_of` is accepted as `ScalarHeadSquare` by unfolding: `shHeadIso` is its associator.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **N3° from five squares of its ladder**: (B°) and the four local squares of (C°). -/
theorem scalarHeadSquare_of (hB : SigmaMirrorHeadSquare dR dS s M N)
    (hMerge : ScalarHeadMergeSquare dS dR s N M) (hAssoc : ScalarHeadAssocSquare dS dR s N M)
    (hBox : ScalarHeadBoxSquare dS dR s N M) (hSplit : ScalarHeadSplitSquare dS dR s N M) :
    ScalarHeadSquare dR dS s M N :=
  scalarHead_of dR dS s M N (kappaMirror_outerHead dR dS s M N) hB
    (kappaMirrorInnerHeadSquare_of dR dS s M N hMerge hAssoc hBox hSplit) (transportScUpSquare dR dS s M N)

/-- **N3°, the scalar-head square of the raw upper rotation**: a scalar at the head of the source of the first datum is carried out
of the raw upper rotation — no hypothesis. -/
theorem scalarHeadSquare : ScalarHeadSquare dR dS s M N :=
  scalarHeadSquare_of dR dS s M N (sigmaMirrorHeadSquare dR dS s M N) (scalarHeadMergeSquare dS dR s N M)
    (scalarHeadAssocSquare dS dR s N M) (scalarHeadBoxSquare dS dR s N M) (scalarHeadSplitSquare dS dR s N M)

end Cattrace.ShadowEventsUpper
