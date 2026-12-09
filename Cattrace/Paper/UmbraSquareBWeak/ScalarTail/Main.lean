import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.OfInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxBraid
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxInterchange
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInnerHead
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInner
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar

/-!
# The scalar-tail square of the raw rearrangement

`scalarTailSquare : ScalarTailSquare dR dS s M N` — the proposition of the statement module
`Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar`, proved with no hypothesis: for events `dR : ShadowEvents R`,
`dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R` and every scalar `s : I ⟶ I`, the raw rearrangement
`κ_{R,S}(M, N) ; σ_{R,S}(M, N) ; κ_{S,R}(N, M)⁻¹` at the sink `dR.ev ≫ s`, followed by the extraction `sc` of the scalar from the
zigzag box of its target word (`Cattrace.Bicategory.Monoidal.ScalarBox`), is the re-bracketing `shTailIso` of its source word
followed by the raw rearrangement at `dR.ev`, whiskered by `s`. The docstrings of this family of modules call it N3. Typed over
`[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ShadowEvents` (typed and proved by SHEAF G4 hand N3, 2026-12-02).

The proof assembles the family:
* `kappaLower_innerScalarTail` — `κ_{R,S}(M, N)` at its inner sink `dS.ev ≫ s`: `kappaLower_innerScalarTail_of` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInner` (one lemma for each of the twenty cells (k1)–(k20) of `κ`) with its four
  hypotheses supplied — the square of (k16) by `scalarOutAssocSquare` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`), of
  (k14) by `scalarOutBraidSquare` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxBraid`), of (k9) by `scalarOutBoxSquare`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxInterchange`), of (k1) by `scalarOutHeadSquare`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInnerHead`);
* `kappaInnerScalarTailSquare : KappaInnerScalarTailSquare dR dS s M N` — the square called (C), the proposition of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage`: the lemma above with the two data exchanged;
* `scalarTailSquare` — by `scalarTailSquare_of_inner` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.OfInner`); it rests on the pasting
  (`scalarTail_of_innerSquare` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Stage`) of (C) with the squares called (A),
  `kappaLower_scalarTail` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter`: `κ` at its outer sink), and (B),
  `sigmaLower_scalarTail` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma`: the swap `σ`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **`κ_{R,S}(M, N)` at its inner sink `E'_S ≫ s`**: followed by the extraction of the scalar from the necklace it is the
extraction `Cattrace.ScalarBox.sc` of the scalar from the zigzag box, followed by `κ_{R,S}(M, N) ▷ s`. -/
theorem kappaLower_innerScalarTail :
    (kappaLower dR (dS.withSink (dS.ev ≫ s)) M N).hom ≫ (neckTailSwap dS dR s N M).hom =
      (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom ≫ (kappaLower dR dS M N).hom ▷ s :=
  kappaLower_innerScalarTail_of dR dS s M N (scalarOutAssocSquare dR.dual R dR.ev dS.ev s)
    (scalarOutBraidSquare dR.dual R (assoc R dS.dual S) dR.ev dS.ev s) (scalarOutBoxSquare dR.dual N dR.ev dS.ev s)
    (scalarOutHeadSquare dR dS s M N)

/-- **Square (C) of N3**: `κ_{S,R}(N, M)` at its inner sink `E'_R ≫ s` (`kappaLower_innerScalarTail` with the two data exchanged). -/
theorem kappaInnerScalarTailSquare : KappaInnerScalarTailSquare dR dS s M N :=
  kappaLower_innerScalarTail dS dR s N M

/-- **N3, the scalar-tail square of the raw rearrangement** (the proposition `ScalarTailSquare`, at the extraction `Cattrace.ScalarBox.sc`):
`Γ_{R,S}[E'_R ≫ s](M, N) ≫ sc = shTailIso ≫ Γ_{R,S}(M, N) ▷ s` for raw events and every scalar `s : I ⟶ I`. -/
theorem scalarTailSquare : ScalarTailSquare dR dS s M N :=
  scalarTailSquare_of_inner dR dS s M N (kappaInnerScalarTailSquare dR dS s M N)

end Cattrace.ShadowEvents
