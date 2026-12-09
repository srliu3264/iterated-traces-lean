import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxComp
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxSymmetry
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.LeftBoxTensorRight
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapClosing
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapStrand
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapUnit
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitAxiom
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitSquare
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Paper.UmbraSquareBWeak.Leaves.LeftSecondMergerTgt
import Cattrace.Paper.UmbraSquareBWeak.Leaves.MidSourceFrame
import Cattrace.Paper.UmbraSquareBWeak.Leaves.MuK
import Cattrace.Paper.UmbraSquareBWeak.Leaves.OpenLoSourceSlot
import Cattrace.Paper.UmbraSquareBWeak.Leaves.RightTailNuFrameReduction
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreProof
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkSource
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTarget
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTargetClosed
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNu
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetryProof
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.TargetPassengersTgt
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTailProof
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.GammaPassSnk
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.GammaPassSrc
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeChase
import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Paper.UmbraSquareBWeak.BraidedPairDatum
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers
import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.LeftBridgeClosed
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CornerL
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CornerR
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHubProof
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubL
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubU
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubUPrime
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreBox
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBox
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Closed
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.Runit
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The two normal forms of the big square agree

One theorem, `TwoDualizableData.normalFormsAgree d M N P : NormalFormsAgree d M N P`, without a hypothesis, over a symmetric weak
monoidal bicategory (assembled by SHEAF G4 hand IN8, 2026-12-02). `NormalFormsAgree d M N P` is the proposition of the statement module
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`: for 2-dualizable data `d` at a 0-cell `A` and 1-cells `M N P : A ⟶ A`,
the normal form of the left column of the big square and the normal form of its right column are the same 2-cell. With the
two bridges that carry each column to its normal form it gives `Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`.

**The proof.** `normalFormsAgree_of_chase` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeChase`) derives the statement from five
propositions of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`. Each is proved here by an application of theorems of
other modules; nothing is stated or defined in this module but the one theorem.

1. `LeftSecondMerger d M N P` — `LeftSecondMerger_of_squares` at the scalar-head unit square
   (`scalarHeadUnitSquare_of_parts` at `unitAxiomSnd` and at the swap of the scalar head past the end of the word,
   `ShadowEvents.scalarSwapHeadEnd_of_regions`, whose regions are the laws `scalarBoxLNat_symmetry`, `scalarBoxLNat_comp`,
   `scalarBoxLNat_tensorRight` of the left scalar box, the two swap squares `bigSqBoxSwap_strand`, `bigSqBoxSwap_unit`, and
   the crossing `scalarBoxCrossBraid_of_braidNatRunit` at the naturality of the braiding at the right unitor,
   `BraidedMonoidalBicategory.braidNat_runit_weak`), at `openLoSourceSlot`, `scalarBoxNatUnit` and `leftSecondMergerTgt`.
2. `SaddleExchange d M P` — `saddleExchange_of_parts` at the two corners `sxL`, `sxR` and at the two curls, each from its hub
   squares: `sxCurl_of_hub` at `sxCurlHub` and `sxCurlBox`; `sxCurl'_of_hub` at `sxHubL`, `sxHubU`, `sxHubU'` and `sxCoreBox`.
3. `FramesAgreeSrc d M N P` — `framesAgreeSrc_of_cocycle_muK` at the cocycle `midCocycle_landed`, at the bridge (U) at the
   source events (`ShadowEventsUpper.uSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Closed`), at the passenger
   squares `ShadowEvents.gammaPassSnkFst` (twice) and `ShadowEvents.gammaPassSrcFst`, and at `midSourceFrame`.
4. `RightPullback d M N P` — `RightPullback_of_passengerFst` at `rhoSinkSlot`, a passenger square
   `ShadowEvents.gammaPassSnkFst`, `scBoxSinkSource`, `scBoxSinkTarget_of_zigScalarBoxSink` at `zigScalarBoxSink`, and
   the frame of the right tail, `rightTailNuFrame_of_scBoxUpSwapNu` at `ShadowEventsUpper.scBoxUpSwapNu_of_core`
   (`MonoidalBicategory.scalarBoxNatSymmetry`, `ShadowEventsUpper.scBoxSeamCore`).
5. `TargetPassengers d M N P` — `TargetPassengers_of_passengers` at the passenger squares `ShadowEvents.gammaPassSnkSnd`,
   `ShadowEvents.gammaPassSrcSnd` and at `targetPassengersTgt`.

**The class.** Everything is typed over and binds `SymmetricMonoidalBicategoryWeak B`.

**Source.** J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems* (arXiv:1908.07497): the umbra
axiom `eq:big_square` of Definition 5.3, verified in the proof of Theorem 6.18. The paper compares each column with the
3-fold twisting map; this proof compares the two columns directly through their normal forms, and no document states the
five propositions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **The two normal forms of the big square agree**: the normal form of the left column and the normal form of the right
column of the big square at `d`, `M`, `N`, `P` are the same 2-cell. The five propositions of the chase, each from the theorems
of its family, then `normalFormsAgree_of_chase`. -/
theorem normalFormsAgree : NormalFormsAgree d M N P :=
  -- the naturality of the braiding at the right unitor, at the dual pair of `d`
  have hRunit : BraidedMonoidalBicategory.BraidNatRunitWeak A d.dual :=
    BraidedMonoidalBicategory.braidNat_runit_weak A d.dual
  -- 1. the second merger of the left column
  have hC1 : MonoidalBicategory.ScalarBoxLNatSymmetry (d.evDual ≫ genSink d P) ((lowerEvents d).sh (N ≫ M)) :=
    MonoidalBicategory.scalarBoxLNat_symmetry _ _
  have hC3 : MonoidalBicategory.ScalarBoxLNatTensorRight (N ≫ M) d.dual (d.evDual ≫ genSink d P) :=
    MonoidalBicategory.scalarBoxLNat_tensorRight _ _ _
  have hC4 : BigSqBoxSwapStrand d.ev (d.evDual ≫ genSink d P) := bigSqBoxSwap_strand _ _
  have hC5 : BigSqBoxSwapUnit (d.evDual ≫ genSink d P) := bigSqBoxSwap_unit _
  have hXi : ScalarBoxCrossBraid A d.dual (d.evDual ≫ genSink d P) := scalarBoxCrossBraid_of_braidNatRunit A d.dual _ hRunit
  have hSwap : ShadowEvents.ScalarSwapHeadEnd (lowerEvents d) (d.evDual ≫ genSink d P) (N ≫ M) :=
    ShadowEvents.scalarSwapHeadEnd_of_regions (lowerEvents d) _ _ hC1
      (MonoidalBicategory.scalarBoxLNat_comp _ _ _) (MonoidalBicategory.scalarBoxLNat_comp _ _ _)
      (MonoidalBicategory.scalarBoxLNat_comp _ _ _) hC3 hC4 hC5 hXi
  have hUnit : UnitAxiomSnd d (N ≫ M) := unitAxiomSnd d (N ≫ M)
  have hS1 : ScalarHeadUnitSquare d (d.evDual ≫ genSink d P) (N ≫ M) (bigSqOp d (d.evDual ≫ genSink d P)) :=
    scalarHeadUnitSquare_of_parts d _ _ hUnit hSwap
  have hMerger : LeftSecondMerger d M N P :=
    LeftSecondMerger_of_squares d M N P hS1 (openLoSourceSlot d P) (scalarBoxNatUnit A (d.evDual ≫ genSink d P))
      (leftSecondMergerTgt d M N P)
  -- 2. the saddle exchange
  have hSaddle : SaddleExchange d M P :=
    saddleExchange_of_parts d P M (sxL d P M) (sxR d P M) (sxCurl_of_hub d P M (sxCurlHub d P M) (sxCurlBox d P M))
      (sxCurl'_of_hub d P M (sxHubL d P M) (sxHubU d P M) (sxHubU' d P M) (sxCoreBox d P M))
  -- 3. the frames agree at the source
  have hCoc : MidCocycle d M N P := midCocycle_landed d M N P
  have hU : UAtSource d M N P := ShadowEventsUpper.uSquare (genSourceEvents d M) (upperEvents d) (d.T ≫ N) P
  have hSrcFst : ShadowEvents.GammaPassSrcFst (bigSqEvK d) (upperEvents d).braided M ((lowerEvents d).T ≫ N) P :=
    ShadowEvents.gammaPassSrcFst (bigSqEvK d) (upperEvents d).braided ((lowerEvents d).T ≫ N) P M
  have hFrames : FramesAgreeSrc d M N P :=
    framesAgreeSrc_of_cocycle_muK d M N P hCoc hU
      (ShadowEvents.gammaPassSnkFst (lowerEvents d) (lowerEvents d) M (N ≫ d.TStar) ((genSinkEvents d P).T))
      (ShadowEvents.gammaPassSnkFst (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) P (bigSqEvK d).T)
      hSrcFst (midSourceFrame d M N P (bigSqMuK d))
  -- 4. the pullback of the right column
  have hZig : ZigScalarBoxSink (lowerEvents d).coev (lowerEvents d).ev ((lowerEvents d).sh M) :=
    zigScalarBoxSink (lowerEvents d).coev (lowerEvents d).ev ((lowerEvents d).sh M)
  have hUpSwap : ShadowEventsUpper.ScBoxUpSwapNu (upperEvents d) (shWord d M) P N :=
    ShadowEventsUpper.scBoxUpSwapNu_of_core (upperEvents d) (shWord d M) P N
      (MonoidalBicategory.scalarBoxNatSymmetry (shWord d M) ((upperEvents d).sh (P ≫ N)))
      (ShadowEventsUpper.scBoxSeamCore (upperEvents d) (shWord d M) P N)
  have hNu : RightTailNuFrame d M N P := rightTailNuFrame_of_scBoxUpSwapNu d M N P hUpSwap
  have hPullback : RightPullback d M N P :=
    RightPullback_of_passengerFst d M N P (rhoSinkSlot d M P)
      (ShadowEvents.gammaPassSnkFst (lowerEvents d) (lowerEventsBraidedUpper d) N P (Cattrace.ScalarBox.scalarBox ((lowerEvents d).sh M)))
      (scBoxSinkSource (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P)
      (scBoxSinkTarget_of_zigScalarBoxSink (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P hZig) hNu
  -- 5. the passengers at the target
  have hSrcSnd : ShadowEvents.GammaPassSrcSnd (lowerEvents d) (bigSqEvBase d) P (N ≫ M) (𝟙 A) :=
    ShadowEvents.gammaPassSrcSnd (lowerEvents d) (bigSqEvBase d) (N ≫ M) (𝟙 A) P
  have hTarget : TargetPassengers d M N P :=
    TargetPassengers_of_passengers d M N P (ShadowEvents.gammaPassSnkSnd (lowerEvents d) (bigSqEvBase d) N P M) hSrcSnd
      (targetPassengersTgt d M N P)
  normalFormsAgree_of_chase d M N P hMerger hSaddle hFrames hPullback hTarget

end TwoDualizableData

end Cattrace
