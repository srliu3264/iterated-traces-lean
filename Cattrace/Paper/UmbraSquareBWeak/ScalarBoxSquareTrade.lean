import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf
import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings

/-!
# The box square of the second box, traded for the scalar-tail square and a sink passenger of the first pair

Two definitions, two propositions and three theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN2, 2026-12-02). The
module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (`bigSq_boxTrade_chase` holds in any category).
All but the last theorem are about raw events `dR : ShadowEvents R`, `dS : ShadowEvents S`, a scalar `s : I ⟶ I` and boxes `M : R ⟶ S`,
`N : S ⟶ R`: no datum, no triangle 2-cell. `[s] = Cattrace.ScalarBox.scalarBox s` is the scalar box; `Cattrace.ScalarBox.scBox`, `Cattrace.ScalarBox.scBoxEnd`, `Cattrace.ScalarBox.sc` are the
extractions of `Cattrace.Bicategory.Monoidal.ScalarBox`.

The box square of the second box, `ShadowEvents.ScalarBoxSndSquare dR dS s M N`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`), says that the raw rotation commutes with the extraction of a scalar box
standing at the END of its second box. It is one of the four hypotheses of `RightPullback_of_squares`
(`Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares`). This module derives it from four other propositions.

* `bigSqSinkScalar e s : (U_{S'} ⊗ [s]) ⊙ e ≅ e ⊙ s` — the scalar box in a sink is the scalar tail of the sink:
  `Cattrace.ScalarBox.scalarBoxTensorLeft`, `Cattrace.ScalarBox.scalarBoxNat e s`, `Cattrace.ScalarBox.scalarBoxUnit s`.
* `bigSqEvBoxSink dR s = dR.withSink ((U ⊗ [s]) ⊙ dR.ev)` — the first pair with the scalar box in its sink.
* `ScBoxSinkSource dR dS s M N : Prop` — no rotation; on the source word `dR.sh (M ⊙ Z_S ⊙ (N ⊙ [s]))`: a re-bracketing, the box into
  the closure sink (`ShadowEvents.shPassSnk` inverted), `bigSqSinkScalar` at the sink and `ShadowEvents.shTailIso` equal a re-bracketing
  followed by `Cattrace.ScalarBox.scBoxEnd`. Not proved in this module.
* `ScBoxSinkTarget dR dS s M N : Prop` — no rotation; on the target word: the box out of the sink of the zigzag (`Cattrace.ZigzagBraided.passLoSnk`
  inverted, `Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), a re-bracketing and `Cattrace.ScalarBox.scBox` equal `bigSqSinkScalar` in
  the sink of the zigzag (`ShadowEvents.shSinkMapTgt`) followed by `Cattrace.ScalarBox.sc`. Not proved in this module.
* `scalarBoxSndSquare_of_passenger : ShadowEvents.ScalarTailSquare dR dS s M N → ShadowEvents.GammaPassSnkFst dR dS M N [s] →
  ScBoxSinkSource dR dS s M N → ScBoxSinkTarget dR dS s M N → ShadowEvents.ScalarBoxSndSquare dR dS s M N`. The first hypothesis is
  the scalar-tail square of `Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar`, the second the sink passenger of the first pair
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`) at the box `[s]`. Proof: the assembly `bigSq_boxTrade_chase` with
  the naturality of the raw rotation in the sink of its first pair, `ShadowEvents.gammaLower_natural_sink`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSink`), along `bigSqSinkScalar dR.ev s`.
* `scalarBoxSndSquare_xnat_of_passenger` — for `d : TwoDualizableData A`, `M N P : A ⟶ A`: the instance
  `ScalarBoxSndSquare_xnat d M N P` (first pair `lowerEvents d`, second pair `lowerEventsBraidedUpper d`, scalar `(lowerEvents d).sh M`, boxes
  `N`, `P`) from the four propositions at that instance.

**Source.** No document states it. It is a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- The assembly of the trade, in any category. -/
theorem bigSq_boxTrade_chase {C : Type*} [Category C] {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : C}
    {G : x0 ⟶ x1} {Gz : x2 ⟶ x3} {Gt : x4 ⟶ x5} {G0w : x6 ⟶ x7}
    {pS : x2 ≅ x8} {aR : x8 ≅ x0} {pT : x3 ≅ x1}
    {srck : x2 ⟶ x4} {tgtk : x3 ⟶ x5} {scS : x5 ⟶ x7} {tailR : x4 ⟶ x6}
    {m : x1 ⟶ x9} {sb : x9 ⟶ x7} {r : x0 ⟶ x8} {sbe : x8 ⟶ x6}
    (hPass : Gz = pS.hom ≫ aR.hom ≫ G ≫ pT.inv)
    (hSink : srck ≫ Gt = Gz ≫ tgtk)
    (hN3 : Gt ≫ scS = tailR ≫ G0w)
    (hE1 : aR.inv ≫ pS.inv ≫ srck ≫ tailR = r ≫ sbe)
    (hE2 : pT.hom ≫ m ≫ sb = tgtk ≫ scS) :
    G ≫ m ≫ sb = r ≫ sbe ≫ G0w := by
  have hG : G = aR.inv ≫ pS.inv ≫ Gz ≫ pT.hom := by
    rw [hPass]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  calc G ≫ m ≫ sb = aR.inv ≫ pS.inv ≫ Gz ≫ (pT.hom ≫ m ≫ sb) := by rw [hG]; simp only [Category.assoc]
    _ = aR.inv ≫ pS.inv ≫ (Gz ≫ tgtk) ≫ scS := by rw [hE2]; simp only [Category.assoc]
    _ = aR.inv ≫ pS.inv ≫ srck ≫ (Gt ≫ scS) := by rw [← hSink]; simp only [Category.assoc]
    _ = (aR.inv ≫ pS.inv ≫ srck ≫ tailR) ≫ G0w := by rw [hN3]; simp only [Category.assoc]
    _ = r ≫ sbe ≫ G0w := by rw [hE1]; simp only [Category.assoc]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

noncomputable section

/-- **`κ`: the scalar box in the sink is the scalar tail**, `(U_{S'} ⊗ [s]) ⊙ e ≅ e ⊙ s` — `Cattrace.ScalarBox.scalarBoxTensorLeft` (the box
under `U ⊗ −`), `scalarBoxNat e s` (the box past the sink), `scalarBoxUnit` (on `I` the box is the scalar). Triangle-free. -/
def bigSqSinkScalar {S S' : B} (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 S' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := S) s) ≫ e ≅ e ≫ s :=
  whiskerRightIso (Cattrace.ScalarBox.scalarBoxTensorLeft S' S s) e ≪≫ Cattrace.ScalarBox.scalarBoxNat e s ≪≫ whiskerLeftIso e (Cattrace.ScalarBox.scalarBoxUnit s)

variable (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- The first pair with the scalar box in its sink: `(C'_R, (U ⊗ [s]) ⊙ E'_R)`. -/
abbrev bigSqEvBoxSink : ShadowEvents R := dR.withSink ((𝟙 dR.dual ⊗ₘ Cattrace.ScalarBox.scalarBox (X := R) s) ≫ dR.ev)

/-- **The source side of the trade** (a proposition; NOT proved here; rotation-free; raw events): on the source word
`sh_R(M ⊙ Z_S ⊙ (N ⊙ [s]))`, `Cattrace.ScalarBox.scBoxEnd` after the re-bracketing is: the re-bracketing, the box into the sink (`shPassSnk`
inverted), `κ` at the sink (`bigSqSinkScalar`), the tail reading (`shTailIso`). -/
def ScBoxSinkSource : Prop :=
  (dR.shMapIso (α_ M (dS.T ≫ N) (Cattrace.ScalarBox.scalarBox s) ≪≫ whiskerLeftIso M (α_ dS.T N (Cattrace.ScalarBox.scalarBox s)))).inv ≫
      (dR.shPassSnk (Cattrace.ScalarBox.scalarBox s) (M ≫ (dS.T ≫ N))).inv ≫
      ShadowEvents.shSinkMapSrc (bigSqEvBoxSink dR s) dS (bigSqSinkScalar dR.ev s).hom M N ≫
      (dR.shTailIso s (M ≫ (dS.T ≫ N))).hom =
    (Cattrace.ScalarBox.shLoMapIso dR.coev dR.ev
        (whiskerLeftIso M (α_ dS.T N (Cattrace.ScalarBox.scalarBox s)).symm ≪≫ (α_ M (dS.T ≫ N) (Cattrace.ScalarBox.scalarBox s)).symm)).hom ≫
      (Cattrace.ScalarBox.scBoxEnd dR.coev dR.ev s (M ≫ (dS.T ≫ N))).hom

/-- **The target side of the trade** (a proposition; NOT proved here; rotation-free; raw events): on the target word
`sh_S(N ⊙ Z(C'_R, (U ⊗ [s]) ⊙ E'_R) ⊙ M)`: "the box out of the zigzag's sink (`Cattrace.ZigzagBraided.passLoSnk` inverted), the re-bracketing,
`Cattrace.ScalarBox.scBox` (the box between `N` and `Z_R ⊙ M` carried out of the word)" is "`κ` in the sink of the zigzag, then `Cattrace.ScalarBox.sc` (the scalar
tail of the zigzag's sink carried out of the word)". -/
def ScBoxSinkTarget : Prop :=
  (dS.shMapIso
        (whiskerLeftIso N
            (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk (Cattrace.ScalarBox.scalarBox s) dR.coev dR.ev).symm M ≪≫ α_ (Cattrace.ScalarBox.scalarBox s) dR.T M) ≪≫
          (α_ N (Cattrace.ScalarBox.scalarBox s) (dR.T ≫ M)).symm)).hom ≫
      (Cattrace.ScalarBox.shLoMapIso dS.coev dS.ev (α_ N (Cattrace.ScalarBox.scalarBox s) (dR.T ≫ M))).hom ≫
      (Cattrace.ScalarBox.scBox dS.coev dS.ev s N (dR.T ≫ M)).hom =
    ShadowEvents.shSinkMapTgt (bigSqEvBoxSink dR s) dS (bigSqSinkScalar dR.ev s).hom M N ≫
      (Cattrace.ScalarBox.sc dS.coev dS.ev dR.coev dR.ev s N M).hom

/-- **THE TRADE**: the box square of the second box follows from the scalar-tail square (the scalar tail at the FIRST pair's sink),
the sink passenger of the first pair at the scalar box (`GammaPassSnkFst`), the two rotation-free readings of the extractions, and the
naturality of the raw rotation in the sink of its first pair (`ShadowEvents.gammaLower_natural_sink`). -/
theorem scalarBoxSndSquare_of_passenger (hN3 : ShadowEvents.ScalarTailSquare dR dS s M N)
    (hPass : ShadowEvents.GammaPassSnkFst dR dS M N (Cattrace.ScalarBox.scalarBox s))
    (hSrc : ScBoxSinkSource dR dS s M N) (hTgt : ScBoxSinkTarget dR dS s M N) :
    ShadowEvents.ScalarBoxSndSquare dR dS s M N :=
  bigSq_boxTrade_chase
    (pS := dR.shPassSnk (Cattrace.ScalarBox.scalarBox s) (M ≫ (dS.T ≫ N)))
    (aR := dR.shMapIso (α_ M (dS.T ≫ N) (Cattrace.ScalarBox.scalarBox s) ≪≫ whiskerLeftIso M (α_ dS.T N (Cattrace.ScalarBox.scalarBox s))))
    (pT := dS.shMapIso
        (whiskerLeftIso N
            (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk (Cattrace.ScalarBox.scalarBox s) dR.coev dR.ev).symm M ≪≫ α_ (Cattrace.ScalarBox.scalarBox s) dR.T M) ≪≫
          (α_ N (Cattrace.ScalarBox.scalarBox s) (dR.T ≫ M)).symm))
    (congrArg Iso.hom hPass)
    (ShadowEvents.gammaLower_natural_sink (bigSqEvBoxSink dR s) dS (bigSqSinkScalar dR.ev s).hom M N)
    hN3 hSrc hTgt

end

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The box square of the second box at the instance of `RightPullback`, from the scalar-tail square at that instance and the sink
passenger**: first pair `(C, E)`, second pair the
braided upper pair `(E* b′, b′C*)`, scalar `⟨M⟩`, boxes `N`, `P`. -/
theorem scalarBoxSndSquare_xnat_of_passenger
    (hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hPass : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEventsBraidedUpper d) N P (Cattrace.ScalarBox.scalarBox ((lowerEvents d).sh M)))
    (hSrc : ScBoxSinkSource (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hTgt : ScBoxSinkTarget (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P) :
    ScalarBoxSndSquare_xnat d M N P :=
  scalarBoxSndSquare_of_passenger (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P hN3 hPass hSrc hTgt

end TwoDualizableData

end Cattrace
