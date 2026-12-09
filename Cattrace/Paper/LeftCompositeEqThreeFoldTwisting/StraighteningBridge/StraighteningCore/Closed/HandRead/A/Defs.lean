import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.CompareThreeShadowsPentagonBraid
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A

/-!
# The hand side of phase A of the hand-stage reading (`lem_left_composite_straightening_core`, part P-H)

G1's hand words of phase A (`hsAHand_k`), G1's cells whiskered into them (`hsAHandStep_k`), the bookkeeping cells
(`hsARebr_*`) and the dictionaries `hsADict_k : hsAHand_k ≅ hsAWord_j` to the engine words of `HandStage.A`.
The definitions are those of the frozen `HandReadA.lean` of the G4 sandbox (hand_read.py), byte for byte; the engine side
(`hsAWord_k`, `hsAStep_k`, `hsAAux_k`, `hsA`) is imported from `HandStage.A`. The reading lemmas `hsL_A*` live in
`…HandRead.A` (statements frozen).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- The hand word `𝔚⁰(𝟙)` = `openFrameG1 (𝟙 X)` (G1's W_A0), 13 factors. -/
abbrev hsAHand0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- The hand word after row A1. -/
abbrev hsAHand1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row A1: `ShadowDatum.k8 (lowerDatum d) (lowerDatum d) M` whiskered into the word (factors 5..6). -/
noncomputable def hsAHandStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand0 d M N P ≅ hsAHand1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k8 (lowerDatum d) (lowerDatum d) M) _ ≪≫ α_ _ _ _))))))

/-- The hand word after row A2. -/
abbrev hsAHand2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row A2: `ShadowDatum.k9 (lowerDatum d) N` whiskered into the word (factors 9..10). -/
noncomputable def hsAHandStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand1 d M N P ≅ hsAHand2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k9 (lowerDatum d) N) _ ≪≫ α_ _ _ _))))))))))

/-- The hand word after row A3. -/
abbrev hsAHand3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row A3: `ShadowDatum.k10 (lowerDatum d) (lowerDatum d) N` whiskered into the word (factors 8..9). -/
noncomputable def hsAHandStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand2 d M N P ≅ hsAHand3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k10 (lowerDatum d) (lowerDatum d) N) _ ≪≫ α_ _ _ _)))))))))

/-- The hand word after row A4. -/
abbrev hsAHand4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row A4: `ShadowDatum.k11 (lowerDatum d) (lowerDatum d) N` whiskered into the word (factors 7..8). -/
noncomputable def hsAHandStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand3 d M N P ≅ hsAHand4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k11 (lowerDatum d) (lowerDatum d) N) _ ≪≫ α_ _ _ _))))))))

/-- The hand word after row A5. -/
abbrev hsAHand5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row A5: `ShadowDatum.k12 (lowerDatum d) (lowerDatum d) N` whiskered into the word (factors 6..7). -/
noncomputable def hsAHandStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand4 d M N P ≅ hsAHand5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k12 (lowerDatum d) (lowerDatum d) N) _ ≪≫ α_ _ _ _)))))))

/-- The hand word after row A6. -/
abbrev hsAHand6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row A6: `unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)` whiskered into the word (factors 5..6). -/
noncomputable def hsAHandStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand5 d M N P ≅ hsAHand6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)) _))))))

/-- The hand word after row A7. -/
abbrev hsAHand7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev

/-- Row A7: `ShadowDatum.k14 (lowerDatum d) (lowerDatum d)` whiskered into the word (factors 7..10). -/
noncomputable def hsAHandStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand6 d M N P ≅ hsAHand7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k14 (lowerDatum d) (lowerDatum d)) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))))))

/-- The hand word after row A8. -/
abbrev hsAHand8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev

/-- Row A8: `pentagonInvPair d.dual A d.dual A` whiskered into the word (factors 8..8). -/
noncomputable def hsAHandStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand7 d M N P ≅ hsAHand8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (pentagonInvPair d.dual A d.dual A) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))))))

/-- The hand word after row A9. -/
abbrev hsAHand9 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (assoc d.dual A (unitObj B)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev

/-- Row A9: `ShadowDatum.k16 (lowerDatum d) (lowerDatum d)` whiskered into the word (factors 11..12). -/
noncomputable def hsAHandStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand8 d M N P ≅ hsAHand9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (ShadowDatum.k16 (lowerDatum d) (lowerDatum d)) _ ≪≫ α_ _ _ _))))))))))))

/-- The hand word after row A10. -/
abbrev hsAHand10 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (runit (d.dual ⊗ A)) ≫ d.ev

/-- Row A10: `(rightTwoUnitor d.dual A).symm` whiskered into the word (factors 12..13). -/
noncomputable def hsAHandStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand9 d M N P ≅ hsAHand10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rightTwoUnitor d.dual A).symm) _)))))))))))))

/-- The hand word after row A11. -/
abbrev hsAHand11 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B)) ≫ (runit (unitObj B))

/-- Row A11: `ShadowDatum.k18 (lowerDatum d)` whiskered into the word (factors 12..13). -/
noncomputable def hsAHandStep11 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand10 d M N P ≅ hsAHand11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((ShadowDatum.k18 (lowerDatum d))))))))))))))

/-- The hand word after row A12. -/
abbrev hsAHand12 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (d.ev ⊗ₘ d.ev) ≫ (runit (unitObj B))

/-- Row A12: `unitBlockMerge d.ev d.ev` whiskered into the word (factors 11..12). -/
noncomputable def hsAHandStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand11 d M N P ≅ hsAHand12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (unitBlockMerge d.ev d.ev) _))))))))))))

/-- The hand word after row A13. -/
abbrev hsAHand13 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (d.ev ⊗ₘ d.ev) ≫ (lunit (unitObj B))

/-- Row A13: `(unitorsAgreeIso (B := B)).symm` whiskered into the word (factors 12..12). -/
noncomputable def hsAHandStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand12 d M N P ≅ hsAHand13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((unitorsAgreeIso (B := B)).symm)))))))))))))

/-- The braid part of the dictionary at H8: the hand's `a• ⊙ cyclicShift ⊙ a` and the engine's block crossing `⟦(7 6 3) ▷ 4⟧` are
coherence words with the same positioned braiding (`rebr`). -/
noncomputable def hsADict8Rebr (d : TwoDualizableData A) :
    ((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))) ≅
      ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- The dictionary from the hand word `hsAHand0` to the engine word `hsAWord0` (bookkeeping only). -/
noncomputable def hsADict0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand0 d M N P ≅ hsAWord0 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) (whiskerRightIso (connHead d M) ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso ((slotAssemble (𝟙 (A ⊗ d.dual)) d.coev).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (λ_ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word `hsAHand3` to the engine word `hsAWord1` (bookkeeping only). -/
noncomputable def hsADict3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand3 d M N P ≅ hsAWord1 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) (whiskerRightIso ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocUnit A d.dual (A ⊗ d.dual)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)) (assocInv A d.dual (A ⊗ d.dual))) ((assocInv (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) (whiskerRightIso (connPent d) (((N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual)) (whiskerRightIso ((assocInvNat N (𝟙 (d.dual ⊗ A)) (𝟙 d.dual)).symm ≪≫ whiskerRightIso (tensorIdRight N (d.dual ⊗ A) d.dual) (assocInv A (d.dual ⊗ A) d.dual)) (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) (whiskerRightIso (blockInterchange N (assocInv d.dual A d.dual)) ((assocInv A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual)) (whiskerRightIso ((assocInvNat (𝟙 A) d.ev (𝟙 d.dual)).symm) ((runit A ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual))) (whiskerRightIso (whiskerLeftIso (assocInv A (unitObj B) d.dual) (middleTwoUnitor A d.dual) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocCounit A (unitObj B) d.dual) (𝟙 A ⊗ₘ lunit d.dual) ≪≫ λ_ _) ((braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) (whiskerRightIso (tensorLeftComp₃ A (assocInv d.dual A d.dual) (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)) ((braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso ((slotAssemble (𝟙 (A ⊗ d.dual)) d.coev).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (λ_ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word `hsAHand8` to the engine word `hsAWord4` (bookkeeping only). -/
noncomputable def hsADict8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand8 d M N P ≅ hsAWord4 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) (whiskerRightIso ((unitBlockMerge (N ⊗ₘ 𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).symm) ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) (whiskerRightIso ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocUnit A d.dual (A ⊗ d.dual)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)) (assocInv A d.dual (A ⊗ d.dual))) (((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) (whiskerRightIso ((assocInvNat N (𝟙 d.dual) (𝟙 (A ⊗ d.dual))).symm ≪≫ whiskerRightIso (tensorIdRight N d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual))) ((assocInv (A ⊗ d.dual) A d.dual) ≫ (braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (assocInv d.dual (A ⊗ d.dual) A) ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))) (whiskerRightIso (hsADict8Rebr d) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.ev)) ≫ (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (runitInv (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) (whiskerRightIso (tensorLeftComp d.dual (𝟙 A ⊗ₘ d.ev) (runit A)) (d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso ((slotAssemble (𝟙 (A ⊗ d.dual)) d.coev).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (λ_ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- The dictionary at the end of phase A: the bookkeeping rows A9-A13 read backwards, then `hsADict8`. -/
noncomputable def hsADict13 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAHand13 d M N P ≅ hsAWord4 d M N P :=
  (hsAHandStep9 d M N P ≪≫ hsAHandStep10 d M N P ≪≫ hsAHandStep11 d M N P ≪≫ hsAHandStep12 d M N P ≪≫ hsAHandStep13 d M N P).symm ≪≫
    hsADict8 d M N P

end

end TwoDualizableData

end Cattrace
