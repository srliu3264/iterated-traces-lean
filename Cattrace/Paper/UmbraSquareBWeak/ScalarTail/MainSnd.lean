import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Main
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SigmaSnd
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.OfInner

/-!
# The scalar-tail square of the raw rearrangement at the sink of its SECOND pair

`scalarTailSquareSnd : ScalarTailSquareSnd dR dS s M N` — the proposition of
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`, proved with no hypothesis: for events `dR : ShadowEvents R`,
`dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R` and every scalar `s : I ⟶ I`, the raw rearrangement
`κ_{R,S}(M, N) ; σ_{R,S}(M, N) ; κ_{S,R}(N, M)⁻¹` at the sink `dS.ev ≫ s`, followed by the re-bracketing `shTailIso` of its target
word, is the extraction `sc` of the scalar from the zigzag box of its source word
(`Cattrace.Bicategory.Monoidal.ScalarBox`) followed by the raw rearrangement at `dS.ev`, whiskered by `s`. The sink of the
second pair is the inner sink of the source word and the closing sink of the target word. Typed over
`[SymmetricMonoidalBicategoryWeak B]`, in the namespaces `Cattrace.ShadowEvents` and `Cattrace.TwoDualizableData` (typed and proved by
SHEAF G4 hand N3, 2026-12-02).

The proof pastes three squares, those of the scalar-tail square at the first pair (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Main`)
read at the other sink:
* for `κ_{R,S}(M, N)`: `kappaLower_innerScalarTail dR dS s M N` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Main` — `κ` at its
  inner sink;
* for the swap `σ_{R,S}(M, N)`: `sigmaLower_scalarTailSnd` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SigmaSnd`;
* for `κ_{S,R}(N, M)⁻¹`: `kappaLower_scalarTail dS dR s N M` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter` — `κ` at its
  outer sink, with the two pairs exchanged;
and `shTailIso_hom_eq` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.OfInner` (the re-bracketing is a coherence isomorphism).

`TwoDualizableData.scalarTailSquareSnd_braidedUpper d M N P : ScalarTailSquareSnd_braidedUpper d M N P` — the instance at a 2-dualizable datum `d`:
the first pair `lowerEvents d`, the second pair `lowerEventsBraidedUpper d`, the scalar `(lowerEvents d).sh M` and the boxes `N`, `P` (the
proposition and `lowerEventsBraidedUpper` are those of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`; `lowerEvents` is that of
`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **N3 at the second pair, TAIL form**: the raw rearrangement at the sink `E'_S ≫ s` of its second pair, followed by the
re-bracketing of the target word, is the extraction `Cattrace.ScalarBox.sc` of the scalar from the zigzag of the source word followed by the
rearrangement at `E'_S`, whiskered by `s`. -/
theorem scalarTailSquareSnd : ScalarTailSquareSnd dR dS s M N := by
  unfold ScalarTailSquareSnd
  have hC := kappaLower_innerScalarTail dR dS s M N
  have hB := sigmaLower_scalarTailSnd dR dS s M N
  have hA := kappaLower_scalarTail dS dR s N M
  rw [← shTailIso_hom_eq dS s (N ≫ (dR.T ≫ M))] at hA
  have hA' : (kappaLower (dS.withSink (dS.ev ≫ s)) dR N M).inv ≫ (dS.shTailIso s (N ≫ (dR.T ≫ M))).hom =
      (neckTail dS dR s N M).hom ≫ (kappaLower dS dR N M).inv ▷ s := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hA, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight]
  rw [hA', reassoc_of% hB, reassoc_of% hC]

end ShadowEvents

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **N3 at the second pair, at the braided upper pair of a 2-dualizable datum**, TAIL form: first pair `(C, E)`, second pair `(E* ⊙ b′, b′ ⊙ C*)`, the
scalar `⟨M⟩`, boxes `N`, `P`. -/
theorem scalarTailSquareSnd_braidedUpper (M N P : A ⟶ A) : ScalarTailSquareSnd_braidedUpper d M N P :=
  ShadowEvents.scalarTailSquareSnd (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P

end TwoDualizableData

end Cattrace
