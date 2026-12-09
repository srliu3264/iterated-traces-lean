import Cattrace.Paper.UmbraSquareBWeak.LeftBridgeOfScalarTail
import Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Main
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.MainSnd
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings
import Cattrace.Paper.UmbraSquareBWeak.Theta

/-!
# The left bridge closed; `big_square_weak` from the right bridge and the equality of the normal forms; the box trade

Six theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN3, 2026-12-02). The module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind. Data: `d : TwoDualizableData A`, `M N P : A ⟶ A`; the first theorem
is about raw events. The last theorem has the statement of the target `Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`, word for
word, with `Cattrace.UmbraOfSymmetricMonoidal.theta_weak` and `Cattrace.UmbraOfSymmetricMonoidal.thetaDsh_weak`: the bridges of the
route are stated in the target's words; the target itself is not described here.

The scalar-tail square of the raw rearrangement is a theorem for all raw events, `ShadowEvents.scalarTailSquare`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Main`), and so is its form at the second pair at the instance of the route,
`scalarTailSquareSnd_braidedUpper` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.MainSnd`). This module puts them into the statements that had
them as hypotheses.

* `leftBridge : LeftBridge d M N P` — no hypothesis: the left side of the target, on the data `d`, is the insertion of the two
  triangles followed by the left normal form (`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`). Proof:
  `leftBridge_of_scalarTail` (`Cattrace.Paper.UmbraSquareBWeak.LeftBridgeOfScalarTail`) at
  `ShadowEvents.scalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N`.
* `UmbraOfSymmetricMonoidal.bigSquare_weak_of_rightBridge_normalFormsAgree` — for `data : ∀ A : B, TwoDualizableDataWeak A`:
  `RightBridge (data A) M N P → NormalFormsAgree (data A) M N P →` the equation of the target. Proof: `bigSquare_weak_of_bridges`
  (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`) at `leftBridge (data A) M N P`.
* `scalarBoxSndSquare_of_passengerFst` — for raw events `dR`, `dS`, a scalar `s` and boxes `M`, `N`:
  `ShadowEvents.GammaPassSnkFst dR dS M N (Cattrace.ScalarBox.scalarBox s) → ScBoxSinkSource dR dS s M N → ScBoxSinkTarget dR dS s M N →
  ShadowEvents.ScalarBoxSndSquare dR dS s M N`; `scalarBoxSndSquare_of_passenger`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade`) at `ShadowEvents.scalarTailSquare dR dS s M N`.
  `scalarBoxSndSquare_xnat_of_passengerFst` is its instance `ScalarBoxSndSquare_xnat d M N P`.
* `RightPullback_of_passenger : RhoSinkSlot d M P → ScalarTailSquareSnd_braidedUpper d M N P → GammaPassSnkFst … → ScBoxSinkSource … →
  ScBoxSinkTarget … → RightTailNuFrame d M N P → RightPullback d M N P` — `RightPullback_of_squares`
  (`Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares`) with the box square replaced by the passenger and the two readings; and
  `RightPullback_of_passengerFst`, the same without the hypothesis `ScalarTailSquareSnd_braidedUpper d M N P`, by `scalarTailSquareSnd_braidedUpper`.
  The passenger hypothesis is `ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEventsBraidedUpper d) N P (Cattrace.ScalarBox.scalarBox ((lowerEvents d).sh M))`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`), the one hypothesis left that holds a rotation.

**Source.** No document states it. It is a step of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The trade of the box square, without the scalar-tail hypothesis**:
`ScalarBoxSndSquare dR dS s M N` from the first pair's sink passenger at the scalar box
`[s]` (`GammaPassSnkFst`) and the two rotation-free readings; the scalar-tail square is the theorem
`ShadowEvents.scalarTailSquare`. -/
theorem scalarBoxSndSquare_of_passengerFst {R S : B} (dR : ShadowEvents R) (dS : ShadowEvents S)
    (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)
    (hPass : ShadowEvents.GammaPassSnkFst dR dS M N (Cattrace.ScalarBox.scalarBox s))
    (hSrc : ScBoxSinkSource dR dS s M N) (hTgt : ScBoxSinkTarget dR dS s M N) :
    ShadowEvents.ScalarBoxSndSquare dR dS s M N :=
  scalarBoxSndSquare_of_passenger dR dS s M N (ShadowEvents.scalarTailSquare dR dS s M N) hPass hSrc hTgt

variable {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **THE LEFT BRIDGE, closed**: no hypothesis (`leftBridge_of_scalarTail` and `ShadowEvents.scalarTailSquare`). -/
theorem leftBridge : LeftBridge d M N P :=
  leftBridge_of_scalarTail (d := d) (M := M) (N := N) (P := P)
    (hN3 := ShadowEvents.scalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N)

/-- The box square of the second box at the instance of `RightPullback`, without the scalar-tail hypothesis. -/
theorem scalarBoxSndSquare_xnat_of_passengerFst
    (hPass : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEventsBraidedUpper d) N P (Cattrace.ScalarBox.scalarBox ((lowerEvents d).sh M)))
    (hSrc : ScBoxSinkSource (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hTgt : ScBoxSinkTarget (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P) :
    ScalarBoxSndSquare_xnat d M N P :=
  scalarBoxSndSquare_of_passengerFst (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P hPass hSrc hTgt

/-- **`RightPullback` without the box square as a hypothesis**: `RightPullback` from `RhoSinkSlot`, the scalar-tail square at the
second pair in its TAIL form, the first pair's sink
passenger at the scalar box of `⟨M⟩`, the two rotation-free readings and `RightTailNuFrame`. -/
theorem RightPullback_of_passenger (hRho : RhoSinkSlot d M P) (hTail : ScalarTailSquareSnd_braidedUpper d M N P)
    (hPass : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEventsBraidedUpper d) N P (Cattrace.ScalarBox.scalarBox ((lowerEvents d).sh M)))
    (hSrc : ScBoxSinkSource (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hTgt : ScBoxSinkTarget (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hNu : RightTailNuFrame d M N P) :
    RightPullback d M N P :=
  RightPullback_of_squares d M N P hRho hTail (scalarBoxSndSquare_xnat_of_passengerFst d M N P hPass hSrc hTgt) hNu

/-- **`RightPullback` after the scalar-tail square at the second pair**: its TAIL form is the theorem `scalarTailSquareSnd_braidedUpper`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.MainSnd`, no hypothesis),
so `RightPullback` follows from `RhoSinkSlot`, the first pair's sink passenger at the scalar box of `⟨M⟩`, the two
rotation-free readings and `RightTailNuFrame` — ONE hypothesis with a rotation is left (`GammaPassSnkFst`). -/
theorem RightPullback_of_passengerFst (hRho : RhoSinkSlot d M P)
    (hPass : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEventsBraidedUpper d) N P (Cattrace.ScalarBox.scalarBox ((lowerEvents d).sh M)))
    (hSrc : ScBoxSinkSource (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hTgt : ScBoxSinkTarget (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
    (hNu : RightTailNuFrame d M N P) :
    RightPullback d M N P :=
  RightPullback_of_passenger d M N P hRho (scalarTailSquareSnd_braidedUpper d M N P) hPass hSrc hTgt hNu

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- **`big_square_weak`, word for word, from the right bridge and `NormalFormsAgree` alone** at `d = data A`: the left bridge is a theorem
(`TwoDualizableData.leftBridge`). The statement is the text of `UmbraOfSymmetricMonoidal.big_square_weak`. -/
theorem bigSquare_weak_of_rightBridge_normalFormsAgree {A : B} (M N P : A ⟶ A)
    (hR : RightBridge (data A) M N P) (hRR : NormalFormsAgree (data A) M N P) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (theta_weak data M N).hom ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (thetaDsh_weak data N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom :=
  bigSquare_weak_of_bridges data M N P (TwoDualizableData.leftBridge (data A) M N P) hR hRR

end UmbraOfSymmetricMonoidal

end Cattrace
