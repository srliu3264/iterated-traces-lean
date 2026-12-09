import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.C
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.B
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.C

/-!
# Part H' (phase RC): the hand words of block C' and the cells whiskered into them

RIGHT_HAND.md §1.1 row C' (`(rcrKappaPre dU dU P N)⁻¹ = (k17°)⁻¹ … (k1°)⁻¹`), the dictionaries to `HandStage.C` and the reading lemmas `hsR_C*`; the carried `T' = dU.T` is read as `d.TStar` by `pentRTStar` inside the dictionaries from the closing row on.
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

/-- The hand word before block C' (= `hsRBHand4`: `rcrNecklacePre dU dU P N ⊙ (C*_2 ⊗ U_X) ⊙ L_X ⊙ 𝟙 X ⊙ Pi'`, the target of `rcrKappaPre dU dU P N`). -/
abbrev hsRCHand0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- The hand word after row k17. -/
abbrev hsRCHand1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (assocInv (unitObj B) A d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k17: `(leftTwoUnitorAssocInv A d.upperShadowDatum.dual).symm` (block C': `(k17°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factor 9). -/
noncomputable def hsRCHandStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand0 d M N P ≅ hsRCHand1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((leftTwoUnitorAssocInv A d.upperShadowDatum.dual).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))))))))

/-- The hand word after row k16. -/
abbrev hsRCHand2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k16: `(ShadowDatum.k16Mirror d.upperShadowDatum d.upperShadowDatum).symm` (block C': `(k16°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 8..9). -/
noncomputable def hsRCHandStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand1 d M N P ≅ hsRCHand2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k16Mirror d.upperShadowDatum d.upperShadowDatum).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))

/-- The hand word after row k15. -/
abbrev hsRCHand3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k15: `(pentagonInvPairMirror A d.upperShadowDatum.dual A d.upperShadowDatum.dual).symm` (block C': `(k15°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 5..8). -/
noncomputable def hsRCHandStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand2 d M N P ≅ hsRCHand3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((pentagonInvPairMirror A d.upperShadowDatum.dual A d.upperShadowDatum.dual).symm) _))))))

/-- The hand word after row k14. -/
abbrev hsRCHand4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k14: `(ShadowDatum.k14Mirror d.upperShadowDatum d.upperShadowDatum).symm` (block C': `(k14°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 4..7). -/
noncomputable def hsRCHandStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand3 d M N P ≅ hsRCHand4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k14Mirror d.upperShadowDatum d.upperShadowDatum).symm) _ ≪≫ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm)))))

/-- The hand word after row k13. -/
abbrev hsRCHand5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k13: `(blockUnitMerge (𝟙 d.upperShadowDatum.dual ⊗ₘ P) (𝟙 d.upperShadowDatum.dual ⊗ₘ N)).symm` (block C': `(k13°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factor 2). -/
noncomputable def hsRCHandStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand4 d M N P ≅ hsRCHand5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge (𝟙 d.upperShadowDatum.dual ⊗ₘ P) (𝟙 d.upperShadowDatum.dual ⊗ₘ N)).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))

/-- The hand word after row k12. -/
abbrev hsRCHand6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k12: `(ShadowDatum.k12Mirror d.upperShadowDatum d.upperShadowDatum N).symm` (block C': `(k12°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 3..4). -/
noncomputable def hsRCHandStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand5 d M N P ≅ hsRCHand6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k12Mirror d.upperShadowDatum d.upperShadowDatum N).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))

/-- The hand word after row k11. -/
abbrev hsRCHand7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (A ⊗ d.dual) ⊗ₘ N)) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k11: `(ShadowDatum.k11Mirror d.upperShadowDatum d.upperShadowDatum N).symm` (block C': `(k11°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 4..5). -/
noncomputable def hsRCHandStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand6 d M N P ≅ hsRCHand7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k11Mirror d.upperShadowDatum d.upperShadowDatum N).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))

/-- The hand word after row k10. -/
abbrev hsRCHand8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k10: `(ShadowDatum.k10Mirror d.upperShadowDatum d.upperShadowDatum N).symm` (block C': `(k10°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 5..6). -/
noncomputable def hsRCHandStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand7 d M N P ≅ hsRCHand8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k10Mirror d.upperShadowDatum d.upperShadowDatum N).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))))

/-- The hand word after row k9. -/
abbrev hsRCHand9 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k9: `(ShadowDatum.k9Mirror d.upperShadowDatum N).symm` (block C': `(k9°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 6..7). -/
noncomputable def hsRCHandStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand8 d M N P ≅ hsRCHand9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k9Mirror d.upperShadowDatum N).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))

/-- The hand word after row k8. -/
abbrev hsRCHand10 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k8: `(ShadowDatum.k8Mirror d.upperShadowDatum d.upperShadowDatum P).symm` (block C': `(k8°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 2..3). -/
noncomputable def hsRCHandStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand9 d M N P ≅ hsRCHand10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k8Mirror d.upperShadowDatum d.upperShadowDatum P).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))

/-- The hand word after row k7. -/
abbrev hsRCHand11 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k7: `(blockUnitMerge d.upperShadowDatum.coev d.upperShadowDatum.coev).symm` (block C': `(k7°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factor 1). -/
noncomputable def hsRCHandStep11 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand10 d M N P ≅ hsRCHand11 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge d.upperShadowDatum.coev d.upperShadowDatum.coev).symm) _ ≪≫ ((α_ _ _ _).symm).symm))

/-- The hand word after row k6. -/
abbrev hsRCHand12 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc d.dual A (unitObj B)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k6: `(ShadowDatum.k6Mirror d.upperShadowDatum d.upperShadowDatum).symm` (block C': `(k6°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 2..3). -/
noncomputable def hsRCHandStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand11 d M N P ≅ hsRCHand12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k6Mirror d.upperShadowDatum d.upperShadowDatum).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))

/-- The hand word after row k5. -/
abbrev hsRCHand13 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (runitInv (d.dual ⊗ A)) ≫ (assoc d.dual A (unitObj B)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k5: `(ShadowDatum.k5Mirror d.upperShadowDatum).symm` (block C': `(k5°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 0..1). -/
noncomputable def hsRCHandStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand12 d M N P ≅ hsRCHand13 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k5Mirror d.upperShadowDatum).symm) _ ≪≫ ((α_ _ _ _).symm).symm)

/-- The hand word after row k4. -/
abbrev hsRCHand14 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k4: `(runitInvTensor d.upperShadowDatum.dual A).symm` (block C': `(k4°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 1..2). -/
noncomputable def hsRCHandStep14 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand13 d M N P ≅ hsRCHand14 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitInvTensor d.upperShadowDatum.dual A).symm) _))

/-- The hand word after row k3. -/
abbrev hsRCHand15 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k3: `(ShadowDatum.k3Mirror d.upperShadowDatum d.upperShadowDatum P).symm` (block C': `(k3°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 2..3). -/
noncomputable def hsRCHandStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand14 d M N P ≅ hsRCHand15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k3Mirror d.upperShadowDatum d.upperShadowDatum P).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))

/-- The hand word after row k2. -/
abbrev hsRCHand16 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ runitInv A) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k2: `(ShadowDatum.k2Mirror d.upperShadowDatum P).symm` (block C': `(k2°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 1..2). -/
noncomputable def hsRCHandStep16 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand15 d M N P ≅ hsRCHand16 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k2Mirror d.upperShadowDatum P).symm) _ ≪≫ ((α_ _ _ _).symm).symm))

/-- The hand word after row k1. -/
abbrev hsRCHand17 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (P ≫ (d.upperShadowDatum.T ≫ N))) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row k1: `(ShadowDatum.k1Mirror d.upperShadowDatum d.upperShadowDatum P N).symm` (block C': `(k1°)⁻¹` of `rcrKappaPre dU dU P N`), whiskered into the word (factors 1..7). -/
noncomputable def hsRCHandStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand16 d M N P ≅ hsRCHand17 d M N P :=
  whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((ShadowDatum.k1Mirror d.upperShadowDatum d.upperShadowDatum P N).symm) _))

/-- The dictionary before block C' (`hsRCHand0 = hsRBHand4`): the end dictionary of the blocks B' (`hsRBDict4`) regenerated, with the unit slot dropped. -/
noncomputable def hsRCDict0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand0 d M N P ≅ hsRCWord0 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual) ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso ((unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) ((assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N))) (whiskerRightIso (hsRK8 d P) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual))))) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row k15 (`hsRCHand3`) to the engine word `hsRCWord0` (bookkeeping only). -/
noncomputable def hsRCDict3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand3 d M N P ≅ hsRCWord0 d M N P :=
  (hsRCHandStep1 d M N P ≪≫ hsRCHandStep2 d M N P ≪≫ hsRCHandStep3 d M N P).symm ≪≫ hsRCDict0 d M N P

/-- The dictionary from the hand word after row k14 (`hsRCHand4`) to the engine word `hsRCWord3` (bookkeeping only). -/
noncomputable def hsRCDict4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand4 d M N P ≅ hsRCWord3 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual) ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso ((unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) ((assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N))) (whiskerRightIso (hsRK8 d P) ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row k13 (`hsRCHand5`) to the engine word `hsRCWord4` (bookkeeping only). -/
noncomputable def hsRCDict5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand5 d M N P ≅ hsRCWord4 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual) ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK8 d P) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N)))) (whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row k11 (`hsRCHand7`) to the engine word `hsRCWord4` (bookkeeping only). -/
noncomputable def hsRCDict7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand7 d M N P ≅ hsRCWord4 d M N P :=
  (hsRCHandStep6 d M N P ≪≫ hsRCHandStep7 d M N P).symm ≪≫ hsRCDict5 d M N P

/-- The dictionary from the hand word after row k10 (`hsRCHand8`) to the engine word `hsRCWord5` (bookkeeping only). -/
noncomputable def hsRCDict8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand8 d M N P ≅ hsRCWord5 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual) ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK8 d P) ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A))) (whiskerRightIso (hsRK9 d N) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) ((𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row k8 (`hsRCHand10`) to the engine word `hsRCWord5` (bookkeeping only). -/
noncomputable def hsRCDict10 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand10 d M N P ≅ hsRCWord5 d M N P :=
  (hsRCHandStep9 d M N P ≪≫ hsRCHandStep10 d M N P).symm ≪≫ hsRCDict8 d M N P

/-- The dictionary from the hand word after row k4 (`hsRCHand14`) to the engine word `hsRCWord6` (bookkeeping only). -/
noncomputable def hsRCDict14 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand14 d M N P ≅ hsRCWord6 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) ((𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row k3 (`hsRCHand15`) to the engine word `hsRCWord7` (bookkeeping only). -/
noncomputable def hsRCDict15 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand15 d M N P ≅ hsRCWord7 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso (hsRK2 d P) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual)) ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.coevDual ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)))) (whiskerRightIso (tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)) ((𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row k2 (`hsRCHand16`) to the engine word `hsRCWord7` (bookkeeping only). -/
noncomputable def hsRCDict16 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand16 d M N P ≅ hsRCWord7 d M N P :=
  (hsRCHandStep16 d M N P).symm ≪≫ hsRCDict15 d M N P

/-- The dictionary from the hand word after row k1 (`hsRCHand17`) to the engine word `hsRCWord8` (bookkeeping only). -/
noncomputable def hsRCDict17 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCHand17 d M N P ≅ hsRCWord8 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (d.evDual) (whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorLeftComp d.dual d.upperShadowDatum.T N).symm) ((braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P)) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d))) ((𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A)) (whiskerRightIso (Iso.refl (𝟙 (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪≫ λ_ _) ≪⊗≫ Iso.refl _

section C3

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `hsRCHandStep15` with its `k3` typed in the atoms of `d`. -/
theorem hsRCHandStep15_eq :
    hsRCHandStep15 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK3 d P) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl

/-- `hsRCDict14` factored: the middle piece, then the suffix pieces. -/
theorem hsRCDict14_eq :
    hsRCDict14 d M N P =
      (⊗𝟙 : hsRCHand14 d M N P ≅ d.evDual ≫ (hsRAfC3s14 d P ≫ hsRAfC3Suf d M N)) ≪≫
        whiskerLeftIso d.evDual (whiskerRightIso (hsRAfC3C14 d P) (hsRAfC3Suf d M N)) ≪≫
        whiskerLeftIso d.evDual (whiskerLeftIso (hsRAfC3t6 d P) (hsRAfC3SufIso d M N)) ≪≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t6 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord6 d M N P) := by
  ext
  simp only [hsRCDict14, hsRAfC3C14, hsRAfC3SufIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- `hsRCDict15` factored: the middle piece, then the suffix pieces. -/
theorem hsRCDict15_eq :
    hsRCDict15 d M N P =
      (⊗𝟙 : hsRCHand15 d M N P ≅ d.evDual ≫ (hsRAfC3s15 d P ≫ hsRAfC3Suf d M N)) ≪≫
        whiskerLeftIso d.evDual (whiskerRightIso (hsRAfC3C15 d P) (hsRAfC3Suf d M N)) ≪≫
        whiskerLeftIso d.evDual (whiskerLeftIso (hsRAfC3t7 d P) (hsRAfC3SufIso d M N)) ≪≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t7 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord7 d M N P) := by
  ext
  simp only [hsRCDict15, hsRAfC3C15, hsRAfC3SufIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- The engine's `hsRCStep7` is its cell on the middle after the prefix `E*`. -/
theorem hsRCStep7_eq :
    (hsRCStep7 d M N P).hom =
      (⊗𝟙 : hsRCWord6 d M N P ≅ d.evDual ≫ (hsRAfC3t6 d P ≫ hsRAfC3SufE d M N)).hom ≫
        d.evDual ◁ (hsRAfC3Kappa d P ▷ hsRAfC3SufE d M N) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t7 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord7 d M N P).hom := by
  simp only [hsRCStep7, hsRAfC3Kappa, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

theorem hsR_Ck3' :
    (hsRCHandStep15 d M N P).hom ≫ (hsRCDict15 d M N P).hom =
      (hsRCDict14 d M N P).hom ≫ (hsRCStep7 d M N P).hom := by
  have step := hsRAf_rung2 d.evDual (hsRAfC3Eta d P) (hsRAfC3C14 d P) (hsRAfC3C15 d P) (hsRAfC3Kappa d P) (hsRAfC3_core' d P)
    (hsRAfC3SufIso d M N)
  rw [hsRCHandStep15_eq, hsRCDict14_eq, hsRCDict15_eq, hsRCStep7_eq]
  calc _ = (⊗𝟙 : hsRCHand14 d M N P ≅ d.evDual ≫ (hsRAfC3s14 d P ≫ hsRAfC3Suf d M N)).hom ≫
        (d.evDual ◁ (hsRAfC3Eta d P ▷ hsRAfC3Suf d M N) ≫ d.evDual ◁ ((hsRAfC3C15 d P).hom ▷ hsRAfC3Suf d M N) ≫
          d.evDual ◁ (hsRAfC3t7 d P ◁ (hsRAfC3SufIso d M N).hom)) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t7 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord7 d M N P).hom := by
        simp only [hsRAfC3Eta, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand14 d M N P ≅ d.evDual ≫ (hsRAfC3s14 d P ≫ hsRAfC3Suf d M N)).hom ≫
        (d.evDual ◁ ((hsRAfC3C14 d P).hom ▷ hsRAfC3Suf d M N) ≫ d.evDual ◁ (hsRAfC3t6 d P ◁ (hsRAfC3SufIso d M N).hom) ≫
          d.evDual ◁ (hsRAfC3Kappa d P ▷ hsRAfC3SufE d M N)) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t7 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord7 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

end C3

section C10

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `hsRCHandStep6`, `hsRCHandStep7`, `hsRCHandStep8` with their cells typed in the atoms of `d`. -/
theorem hsRCHandStep6_eq :
    hsRCHandStep6 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK12 d N) _ ≪≫ ((α_ _ _ _).symm).symm)))) := rfl
theorem hsRCHandStep7_eq :
    hsRCHandStep7 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK11 d N) _ ≪≫ ((α_ _ _ _).symm).symm))))) := rfl
theorem hsRCHandStep8_eq :
    hsRCHandStep8 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK10 d N) _ ≪≫ ((α_ _ _ _).symm).symm)))))) := rfl

/-- `hsRCDict5` factored for rows k12⁻¹-k10⁻¹: the prefix pieces, the middle pieces up to the sink, the unit. -/
theorem hsRCDict5_eq' :
    hsRCDict5 d M N P =
      (⊗𝟙 : hsRCHand5 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s5 d N P ≫ hsRAfC10Suf d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC10s5 d N P ≫ hsRAfC10Suf d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC10C5 d N P) (hsRAfC10Suf d M)) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerLeftIso (hsRAfC10t4 d N P) (hsRAfC10SufIso d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC10t4 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord4 d M N P) := by
  ext
  simp only [hsRCDict5, hsRAfCPreIso, hsRAfC10C5, hsRAfC10SufIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- `hsRCDict8` factored: the prefix pieces, the middle pieces, the unit. -/
theorem hsRCDict8_eq :
    hsRCDict8 d M N P =
      (⊗𝟙 : hsRCHand8 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC10C8 d N P) (hsRAfC10Suf d M)) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerLeftIso (hsRAfC10t5 d N P) (hsRAfC10SufIso d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC10t5 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord5 d M N P) := by
  ext
  simp only [hsRCDict8, hsRAfCPreIso, hsRAfC10C8, hsRAfC10SufIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- The engine's `hsRCStep5` is its cell on the middle after the prefix. -/
theorem hsRCStep5_eq :
    (hsRCStep5 d M N P).hom =
      (⊗𝟙 : hsRCWord4 d M N P ≅ hsRAfCPreE d ≫ (hsRAfC10t4 d N P ≫ hsRAfC10SufE d M)).hom ≫
        hsRAfCPreE d ◁ (hsRAfC10Kappa d N P ▷ hsRAfC10SufE d M) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC10t5 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord5 d M N P).hom := by
  simp only [hsRCStep5, hsRAfC10Kappa, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- Rows k12⁻¹, k11⁻¹, k10⁻¹ together, through `hsRCDict5` and `hsRCDict8`. -/
theorem hsRAfC10_three :
    (hsRCHandStep6 d M N P ≪≫ hsRCHandStep7 d M N P ≪≫ hsRCHandStep8 d M N P).hom ≫ (hsRCDict8 d M N P).hom =
      (hsRCDict5 d M N P).hom ≫ (hsRCStep5 d M N P).hom := by
  have step := hsRAf_rung3 (hsRAfCPreIso d) (hsRAfC10Eta d N P) (hsRAfC10C5 d N P) (hsRAfC10C8 d N P) (hsRAfC10Kappa d N P)
    (hsRAfC10_core' d N P) (hsRAfC10SufIso d M)
  rw [hsRCHandStep6_eq, hsRCHandStep7_eq, hsRCHandStep8_eq, hsRCDict5_eq', hsRCDict8_eq, hsRCStep5_eq]
  calc _ = (⊗𝟙 : hsRCHand5 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s5 d N P ≫ hsRAfC10Suf d M)).hom ≫
        (hsRAfCPreH d ◁ (hsRAfC10Eta d N P ▷ hsRAfC10Suf d M) ≫
          (hsRAfCPreIso d).hom ▷ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC10C8 d N P).hom ▷ hsRAfC10Suf d M) ≫
          hsRAfCPreE d ◁ (hsRAfC10t5 d N P ◁ (hsRAfC10SufIso d M).hom)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC10t5 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord5 d M N P).hom := by
        simp only [hsRAfC10Eta, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
          Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand5 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s5 d N P ≫ hsRAfC10Suf d M)).hom ≫
        ((hsRAfCPreIso d).hom ▷ (hsRAfC10s5 d N P ≫ hsRAfC10Suf d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC10C5 d N P).hom ▷ hsRAfC10Suf d M) ≫
          hsRAfCPreE d ◁ (hsRAfC10t4 d N P ◁ (hsRAfC10SufIso d M).hom) ≫
          hsRAfCPreE d ◁ (hsRAfC10Kappa d N P ▷ hsRAfC10SufE d M)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC10t5 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord5 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

theorem hsR_Ck10' :
    (hsRCHandStep8 d M N P).hom ≫ (hsRCDict8 d M N P).hom =
      (hsRCDict7 d M N P).hom ≫ (hsRCStep5 d M N P).hom := by
  have h := hsRAfC10_three d M N P
  simp only [Iso.trans_hom, Category.assoc] at h
  simp only [hsRCDict7, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

end C10

section C1

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `hsRCHandStep16`, `hsRCHandStep17` with their cells typed in the atoms of `d`. -/
theorem hsRCHandStep16_eq :
    hsRCHandStep16 d M N P =
      whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK2 d P) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
theorem hsRCHandStep17_eq :
    hsRCHandStep17 d M N P =
      whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (hsRK1 d P N) _)) := rfl

/-- `hsRCDict15` factored for rows k2⁻¹-k1⁻¹: the middle pieces, the unit. -/
theorem hsRCDict15_eq'' :
    hsRCDict15 d M N P =
      (⊗𝟙 : hsRCHand15 d M N P ≅ d.evDual ≫ (hsRAfC1s15 d N P ≫ hsRAfC10Suf d M)) ≪≫
        whiskerLeftIso d.evDual (whiskerRightIso (hsRAfC1C15 d N P) (hsRAfC10Suf d M)) ≪≫
        whiskerLeftIso d.evDual (whiskerLeftIso (hsRAfC1t7 d N P) (hsRAfC10SufIso d M)) ≪≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC1t7 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord7 d M N P) := by
  ext
  simp only [hsRCDict15, hsRAfC1C15, hsRAfC10SufIso, hsRAfC10Tl, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- `hsRCDict17` factored: the middle pieces, the unit. -/
theorem hsRCDict17_eq :
    hsRCDict17 d M N P =
      (⊗𝟙 : hsRCHand17 d M N P ≅ d.evDual ≫ (hsRAfC1s17 d N P ≫ hsRAfC10Suf d M)) ≪≫
        whiskerLeftIso d.evDual (whiskerRightIso (hsRAfC1C17 d N P) (hsRAfC10Suf d M)) ≪≫
        whiskerLeftIso d.evDual (whiskerLeftIso (hsRAfC1t8 d N P) (hsRAfC10SufIso d M)) ≪≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC1t8 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord8 d M N P) := by
  ext
  simp only [hsRCDict17, hsRAfC1C17, hsRAfC10SufIso, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- The engine's `hsRCStep8` is its cell on the middle after `E*`. -/
theorem hsRCStep8_eq :
    (hsRCStep8 d M N P).hom =
      (⊗𝟙 : hsRCWord7 d M N P ≅ d.evDual ≫ (hsRAfC1t7 d N P ≫ hsRAfC10SufE d M)).hom ≫
        d.evDual ◁ (hsRAfC1Kappa d N P ▷ hsRAfC10SufE d M) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC1t8 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord8 d M N P).hom := by
  simp only [hsRCStep8, hsRAfC1Kappa, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- Rows k2⁻¹, k1⁻¹ together, through `hsRCDict15` and `hsRCDict17`. -/
theorem hsRAfC1_two :
    (hsRCHandStep16 d M N P ≪≫ hsRCHandStep17 d M N P).hom ≫ (hsRCDict17 d M N P).hom =
      (hsRCDict15 d M N P).hom ≫ (hsRCStep8 d M N P).hom := by
  have step := hsRAf_rung2 d.evDual (hsRAfC1Eta d N P) (hsRAfC1C15 d N P) (hsRAfC1C17 d N P) (hsRAfC1Kappa d N P)
    (hsRAfC1_core d N P) (hsRAfC10SufIso d M)
  rw [hsRCHandStep16_eq, hsRCHandStep17_eq, hsRCDict15_eq'', hsRCDict17_eq, hsRCStep8_eq]
  calc _ = (⊗𝟙 : hsRCHand15 d M N P ≅ d.evDual ≫ (hsRAfC1s15 d N P ≫ hsRAfC10Suf d M)).hom ≫
        (d.evDual ◁ (hsRAfC1Eta d N P ▷ hsRAfC10Suf d M) ≫ d.evDual ◁ ((hsRAfC1C17 d N P).hom ▷ hsRAfC10Suf d M) ≫
          d.evDual ◁ (hsRAfC1t8 d N P ◁ (hsRAfC10SufIso d M).hom)) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC1t8 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord8 d M N P).hom := by
        simp only [hsRAfC1Eta, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
          Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand15 d M N P ≅ d.evDual ≫ (hsRAfC1s15 d N P ≫ hsRAfC10Suf d M)).hom ≫
        (d.evDual ◁ ((hsRAfC1C15 d N P).hom ▷ hsRAfC10Suf d M) ≫ d.evDual ◁ (hsRAfC1t7 d N P ◁ (hsRAfC10SufIso d M).hom) ≫
          d.evDual ◁ (hsRAfC1Kappa d N P ▷ hsRAfC10SufE d M)) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC1t8 d N P ≫ hsRAfC10SufE d M) ≅ hsRCWord8 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

theorem hsR_Ck1' :
    (hsRCHandStep17 d M N P).hom ≫ (hsRCDict17 d M N P).hom =
      (hsRCDict16 d M N P).hom ≫ (hsRCStep8 d M N P).hom := by
  have h := hsRAfC1_two d M N P
  simp only [Iso.trans_hom, Category.assoc] at h
  simp only [hsRCDict16, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

end C1

section C4

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

theorem hsRCHandStep9_eq :
    hsRCHandStep9 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫
        whiskerRightIso (hsRK9 d N) _ ≪≫ ((α_ _ _ _).symm).symm))))))) := rfl
theorem hsRCHandStep10_eq :
    hsRCHandStep10 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK8 d P) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
theorem hsRCHandStep11_eq :
    hsRCHandStep11 d M N P =
      whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge d.evDual d.evDual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) := rfl
theorem hsRCHandStep12_eq :
    hsRCHandStep12 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRAfK6G d.dual A d.evDual) _ ≪≫ ((α_ _ _ _).symm).symm))) := rfl
theorem hsRCHandStep13_eq :
    hsRCHandStep13 d M N P =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitInvNaturality d.evDual).symm) _ ≪≫ ((α_ _ _ _).symm).symm) := rfl
theorem hsRCHandStep14_eq :
    hsRCHandStep14 d M N P =
      whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitInvTensor d.dual A).symm) _)) := rfl

/-- `hsRCDict8` factored for rows k9⁻¹-k4⁻¹: the prefix pieces, the box moves (in the hand's order), the tail pieces. -/
theorem hsRCDict8_eq' :
    hsRCDict8 d M N P =
      (⊗𝟙 : hsRCHand8 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC4Eta₀ d N P) (hsRAfC10Suf d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ ((hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≫
          hsRAfC10Suf d M) ≅ hsRAfC4Head5 d ≫ hsRAfC4Tail10 d M N P) ≪≫
        whiskerLeftIso (hsRAfC4Head5 d) (hsRAfC4TailIso d M N P) ≪≫
        (⊗𝟙 : hsRAfC4Head5 d ≫ hsRAfC4TailE d M N P ≅ hsRCWord5 d M N P) := by
  ext
  simp only [hsRCDict8, hsRAfCPreIso, hsRAfC4Eta₀, hsRAfC4TailIso, hsRAfC10SufIso, hsRAfC10Tl, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 (hsRCHand8 d M N P) ⊗≫
        runitInv (unitObj B) ◁ ((unitBlockMerge d.evDual d.evDual).inv ▷ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ⊗≫
        Swallowtail.lunitInvIsoRunitInv.inv ▷ (𝟙 (unitObj B) ⊗ₘ d.evDual) ▷ ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ≫
          (DualPair.lunitInvNat d.evDual).hom ▷ ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ⊗≫
        hsRAfCPreE d ◁
          ((hsRK8 d P).hom ▷ ((hsRAfC10a d ≫ hsRAfC10e d) ≫ (((𝟙 d.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ hsRAfC10l d) ≫ hsRAfC10Suf d M)) ≫
            (hsRAfC10aX d ≫ hsRAfC10P' d P) ◁ ((hsRAfC10a d ≫ hsRAfC10e d) ◁ ((hsRK9 d N).hom ▷ hsRAfC10Suf d M))) ⊗≫
        hsRAfCPreE d ◁ ((hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
          ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ ((𝟙 d.dual ⊗ₘ N) ≫ hsRAfC10Suf d M))) ⊗≫
        𝟙 (hsRCWord5 d M N P) := by
        bicategory
    _ = 𝟙 (hsRCHand8 d M N P) ⊗≫
        runitInv (unitObj B) ◁ ((unitBlockMerge d.evDual d.evDual).inv ▷ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ⊗≫
        Swallowtail.lunitInvIsoRunitInv.inv ▷ (𝟙 (unitObj B) ⊗ₘ d.evDual) ▷ ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ≫
          (DualPair.lunitInvNat d.evDual).hom ▷ ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ⊗≫
        hsRAfCPreE d ◁
          ((hsRAfC10Wb d P ≫ hsRAfC10aX d) ◁ ((hsRAfC10a d ≫ hsRAfC10e d) ◁ ((hsRK9 d N).hom ▷ hsRAfC10Suf d M)) ≫
            (hsRK8 d P).hom ▷ ((hsRAfC10a d ≫ hsRAfC10e d) ≫ ((hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≫ hsRAfC10Suf d M))) ⊗≫
        hsRAfCPreE d ◁ ((hsRAfC10aX d ≫ hsRAfC10P' d P) ◁
          ((tensorLeftComp₃ d.dual (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A)).hom ▷ ((𝟙 d.dual ⊗ₘ N) ≫ hsRAfC10Suf d M))) ⊗≫
        𝟙 (hsRCWord5 d M N P) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- `hsRCDict14` factored: the merge of the top source on the head, the tail pieces. -/
theorem hsRCDict14_eq' :
    hsRCDict14 d M N P =
      (⊗𝟙 : hsRCHand14 d M N P ≅ hsRAfC4Head14 d ≫ hsRAfC4Tail10 d M N P) ≪≫
        whiskerRightIso (whiskerLeftIso d.evDual (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual))) (hsRAfC4Tail10 d M N P) ≪≫
        whiskerLeftIso (hsRAfC4HeadE d) (hsRAfC4TailIso d M N P) ≪≫
        (⊗𝟙 : hsRAfC4HeadE d ≫ hsRAfC4TailE d M N P ≅ hsRCWord6 d M N P) := by
  ext
  simp only [hsRCDict14, hsRAfC4TailIso, hsRAfC10SufIso, hsRAfC10Tl, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- Rows k9⁻¹-k4⁻¹ together, through `hsRCDict8` and `hsRCDict14`. -/
theorem hsRAfC4_six :
    (hsRCHandStep9 d M N P ≪≫ hsRCHandStep10 d M N P ≪≫ hsRCHandStep11 d M N P ≪≫ hsRCHandStep12 d M N P ≪≫
        hsRCHandStep13 d M N P ≪≫ hsRCHandStep14 d M N P).hom ≫ (hsRCDict14 d M N P).hom =
      (hsRCDict8 d M N P).hom ≫ (hsRCStep6 d M N P).hom := by
  have core : hsRAfC4EngHead d = hsRAfC4HandHead d := (hsRAf_srcBlock d.dual A d.evDual).symm
  rw [hsRCHandStep9_eq, hsRCHandStep10_eq, hsRCHandStep11_eq, hsRCHandStep12_eq, hsRCHandStep13_eq, hsRCHandStep14_eq,
    hsRCDict8_eq', hsRCDict14_eq']
  have hL : (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫
        whiskerRightIso (hsRK9 d N) _ ≪≫ ((α_ _ _ _).symm).symm))))))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRK8 d P) _ ≪≫ ((α_ _ _ _).symm).symm))) ≪≫
      whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge d.evDual d.evDual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRAfK6G d.dual A d.evDual) _ ≪≫ ((α_ _ _ _).symm).symm))) ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitInvNaturality d.evDual).symm) _ ≪≫ ((α_ _ _ _).symm).symm) ≪≫
      whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((runitInvTensor d.dual A).symm) _)) :
        hsRCHand8 d M N P ≅ hsRCHand14 d M N P).hom ≫
      ((⊗𝟙 : hsRCHand14 d M N P ≅ hsRAfC4Head14 d ≫ hsRAfC4Tail10 d M N P) ≪≫
        whiskerRightIso (whiskerLeftIso d.evDual (tensorLeftComp d.dual (runitInv A) (𝟙 A ⊗ₘ d.evDual))) (hsRAfC4Tail10 d M N P) ≪≫
        whiskerLeftIso (hsRAfC4HeadE d) (hsRAfC4TailIso d M N P) ≪≫
        (⊗𝟙 : hsRAfC4HeadE d ≫ hsRAfC4TailE d M N P ≅ hsRCWord6 d M N P)).hom =
      (⊗𝟙 : hsRCHand8 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)).hom ≫
        hsRAfCPreH d ◁ ((hsRAfC4Eta₀ d N P).hom ▷ hsRAfC10Suf d M) ≫
        (⊗𝟙 : hsRAfCPreH d ≫ ((hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≫
          hsRAfC10Suf d M) ≅ hsRAfC4Head10 d ≫ hsRAfC4Tail10 d M N P).hom ≫
        (hsRAfC4HandHead d).hom ▷ hsRAfC4Tail10 d M N P ≫ hsRAfC4HeadE d ◁ (hsRAfC4TailIso d M N P).hom ≫
        (⊗𝟙 : hsRAfC4HeadE d ≫ hsRAfC4TailE d M N P ≅ hsRCWord6 d M N P).hom := by
    simp only [hsRAfC4Eta₀, hsRAfC4HandHead, hsRAfSrcHandG, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
      Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  have hR : ((⊗𝟙 : hsRCHand8 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC4Eta₀ d N P) (hsRAfC10Suf d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ ((hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≫
          hsRAfC10Suf d M) ≅ hsRAfC4Head5 d ≫ hsRAfC4Tail10 d M N P) ≪≫
        whiskerLeftIso (hsRAfC4Head5 d) (hsRAfC4TailIso d M N P) ≪≫
        (⊗𝟙 : hsRAfC4Head5 d ≫ hsRAfC4TailE d M N P ≅ hsRCWord5 d M N P)).hom ≫ (hsRCStep6 d M N P).hom =
      (⊗𝟙 : hsRCHand8 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M)).hom ≫
        hsRAfCPreH d ◁ ((hsRAfC4Eta₀ d N P).hom ▷ hsRAfC10Suf d M) ≫
        (⊗𝟙 : hsRAfCPreH d ≫ ((hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫ (𝟙 d.dual ⊗ₘ N)) ≫
          hsRAfC10Suf d M) ≅ hsRAfC4Head10 d ≫ hsRAfC4Tail10 d M N P).hom ≫
        (hsRAfC4HandHead d).hom ▷ hsRAfC4Tail10 d M N P ≫ hsRAfC4HeadE d ◁ (hsRAfC4TailIso d M N P).hom ≫
        (⊗𝟙 : hsRAfC4HeadE d ≫ hsRAfC4TailE d M N P ≅ hsRCWord6 d M N P).hom := by
    rw [← core]
    simp only [hsRCStep6, hsRAfC4EngHead, hsRAfSrcEngG, hsRAfCPreIso_eq, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
      Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
    calc _ = 𝟙 _ ⊗≫
          ((hsRAfPreIsoG d.dual A d.evDual).hom ▷ (hsRAfC10s8 d N P ≫ hsRAfC10Suf d M) ≫
            hsRAfCPreE d ◁ ((hsRAfC4Eta₀ d N P).hom ▷ hsRAfC10Suf d M)) ⊗≫
          (hsRAfC4Head5 d ◁ (hsRAfC4TailIso d M N P).hom ≫ (srcEmptyPast d.evDual d.evDual).hom ▷ hsRAfC4TailE d M N P) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫
          (hsRAfCPreH d ◁ ((hsRAfC4Eta₀ d N P).hom ▷ hsRAfC10Suf d M) ≫
            (hsRAfPreIsoG d.dual A d.evDual).hom ▷ ((hsRAfC10aX d ≫ hsRAfC10P' d P ≫ hsRAfC10a d ≫ hsRAfC10e d ≫ hsRAfC10l d ≫
              (𝟙 d.dual ⊗ₘ N)) ≫ hsRAfC10Suf d M)) ⊗≫
          ((srcEmptyPast d.evDual d.evDual).hom ▷ hsRAfC4Tail10 d M N P ≫ hsRAfC4HeadE d ◁ (hsRAfC4TailIso d M N P).hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]
      _ = _ := by bicategory
  rw [hL, hR]

theorem hsR_Ck4' :
    (hsRCHandStep11 d M N P ≪≫ hsRCHandStep12 d M N P ≪≫ hsRCHandStep13 d M N P ≪≫ hsRCHandStep14 d M N P).hom ≫ (hsRCDict14 d M N P).hom =
      (hsRCDict10 d M N P).hom ≫ (hsRCStep6 d M N P).hom := by
  have h := hsRAfC4_six d M N P
  simp only [Iso.trans_hom, Category.assoc] at h ⊢
  simp only [hsRCDict10, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

end C4

section C13

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `hsRCHandStep5` with its cell typed in the atoms of `d`. -/
theorem hsRCHandStep5_eq :
    hsRCHandStep5 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) _ ≪≫
        ((α_ _ _ _).symm).symm))) := rfl

/-- `hsRCDict4` factored: the prefix pieces, the box pieces, the suffix pieces. -/
theorem hsRCDict4_eq :
    hsRCDict4 d M N P =
      (⊗𝟙 : hsRCHand4 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC13C4 d N P) (hsRAfC13Suf d M)) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerLeftIso (hsRAfC13t3 d N P) (hsRAfC13SufIso d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord3 d M N P) := by
  ext
  simp only [hsRCDict4, hsRAfCPreIso, hsRAfC13C4, hsRAfC13SufIso, squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- `hsRCDict5` factored: the prefix pieces, the box pieces, the suffix pieces. -/
theorem hsRCDict5_eq :
    hsRCDict5 d M N P =
      (⊗𝟙 : hsRCHand5 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s5 d N P ≫ hsRAfC13Suf d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC13s5 d N P ≫ hsRAfC13Suf d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC13C5 d N P) (hsRAfC13Suf d M)) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerLeftIso (hsRAfC13t4 d N P) (hsRAfC13SufIso d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t4 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord4 d M N P) := by
  ext
  simp only [hsRCDict5, hsRAfCPreIso, hsRAfC13C5, hsRAfC13SufIso, squarePaste, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- The engine's `hsRCStep4` is its cell on the middle after the prefix. -/
theorem hsRCStep4_eq :
    (hsRCStep4 d M N P).hom =
      (⊗𝟙 : hsRCWord3 d M N P ≅ hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC13SufE d M)).hom ≫
        hsRAfCPreE d ◁ (hsRAfC13Kappa d N P ▷ hsRAfC13SufE d M) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t4 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord4 d M N P).hom := by
  simp only [hsRCStep4, hsRAfC13Kappa, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

theorem hsR_Ck13' :
    (hsRCHandStep5 d M N P).hom ≫ (hsRCDict5 d M N P).hom =
      (hsRCDict4 d M N P).hom ≫ (hsRCStep4 d M N P).hom := by
  have step := hsRAf_rung3 (hsRAfCPreIso d) (hsRAfC13Eta d N P) (hsRAfC13C4 d N P) (hsRAfC13C5 d N P) (hsRAfC13Kappa d N P)
    (hsRAfC13_core d N P) (hsRAfC13SufIso d M)
  rw [hsRCHandStep5_eq, hsRCDict4_eq, hsRCDict5_eq, hsRCStep4_eq]
  calc _ = (⊗𝟙 : hsRCHand4 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M)).hom ≫
        (hsRAfCPreH d ◁ (hsRAfC13Eta d N P ▷ hsRAfC13Suf d M) ≫
          (hsRAfCPreIso d).hom ▷ (hsRAfC13s5 d N P ≫ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC13C5 d N P).hom ▷ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ (hsRAfC13t4 d N P ◁ (hsRAfC13SufIso d M).hom)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t4 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord4 d M N P).hom := by
        simp only [hsRAfC13Eta, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand4 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M)).hom ≫
        ((hsRAfCPreIso d).hom ▷ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC13C4 d N P).hom ▷ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ (hsRAfC13t3 d N P ◁ (hsRAfC13SufIso d M).hom) ≫
          hsRAfCPreE d ◁ (hsRAfC13Kappa d N P ▷ hsRAfC13SufE d M)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t4 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord4 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

end C13

section C14

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

theorem hsRK16_eq : hsRK16 d = hsRAfK16G d.dual A d.dual A d.coevDual := rfl
theorem hsRK14_eq : hsRK14 d = hsRAfK14G d.dual A d.dual A d.coevDual := rfl
theorem hsRCAux1_eq : hsRCAux1 d M N P = hsRAfG14Aux1 d.dual A d.dual A := rfl
theorem hsRCAux2_eq : hsRCAux2 d M N P = hsRAfG14Aux2 d.dual A d.dual A := rfl

/-- The hand steps of rows k17⁻¹-k14⁻¹ with their cells typed in the atoms of `d`. -/
theorem hsRCHandStep1_eq :
    hsRCHandStep1 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
        (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((leftTwoUnitorAssocInv A d.dual).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))) := rfl
theorem hsRCHandStep2_eq :
    hsRCHandStep2 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
        (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (hsRAfK16G d.dual A d.dual A d.coevDual) _ ≪≫ ((α_ _ _ _).symm).symm))))))))) := rfl
theorem hsRCHandStep3_eq :
    hsRCHandStep3 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((pentagonInvPairMirror A d.dual A d.dual).symm) _)))))) := rfl
theorem hsRCHandStep4_eq :
    hsRCHandStep4 d M N P =
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (hsRAfK14G d.dual A d.dual A d.coevDual) _ ≪≫
        (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).symm))))) := rfl

/-- `hsRCDict0` factored: the prefix pieces, the box pieces, the suffix pieces. -/
theorem hsRCDict0_eq :
    hsRCDict0 d M N P =
      (⊗𝟙 : hsRCHand0 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC14SufH0 d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC13s4 d N P ≫ hsRAfC14SufH0 d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC13C4 d N P) (hsRAfC14SufH0 d M)) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerLeftIso (hsRAfC13t3 d N P) (hsRAfC14SufIso0 d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC14SufE0 d M) ≅ hsRCWord0 d M N P) := by
  ext
  simp only [hsRCDict0, hsRAfCPreIso, hsRAfC13C4, hsRAfC14SufIso0, hsRAfG14Dict0, squarePaste, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- `hsRCDict4` factored for row k14⁻¹: the prefix pieces, the box pieces, the suffix pieces. -/
theorem hsRCDict4_eq' :
    hsRCDict4 d M N P =
      (⊗𝟙 : hsRCHand4 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC14SufH4 d M)) ≪≫
        whiskerRightIso (hsRAfCPreIso d) (hsRAfC13s4 d N P ≫ hsRAfC14SufH4 d M) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerRightIso (hsRAfC13C4 d N P) (hsRAfC14SufH4 d M)) ≪≫
        whiskerLeftIso (hsRAfCPreE d) (whiskerLeftIso (hsRAfC13t3 d N P) (hsRAfC14SufIso4 d M)) ≪≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC14SufE3 d M) ≅ hsRCWord3 d M N P) := by
  ext
  simp only [hsRCDict4, hsRAfCPreIso, hsRAfC13C4, hsRAfC14SufIso4, hsRAfG14Dict4, squarePaste, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  bicategory

/-- The engine's steps 1-3 are the generic cells on the suffix after the prefix and the box part. -/
theorem hsRCSteps123_eq :
    (hsRCStep1 d M N P ≪≫ hsRCStep2 d M N P ≪≫ hsRCStep3 d M N P).hom =
      (⊗𝟙 : hsRCWord0 d M N P ≅ hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC14SufE0 d M)).hom ≫
        hsRAfCPreE d ◁ (hsRAfC13t3 d N P ◁ hsRAfC14Kappa d M) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC14SufE3 d M) ≅ hsRCWord3 d M N P).hom := by
  simp only [hsRCStep1, hsRCStep2, hsRCStep3, hsRCAux1_eq, hsRCAux2_eq, hsRAfC14Kappa, hsRAfG14Eng1, hsRAfG14Eng2, hsRAfG14Eng3,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- Rows k17⁻¹-k14⁻¹ together, through `hsRCDict0` and `hsRCDict4`, from the generic statement. -/
theorem hsRAfC14_four
    (G : (hsRAfG14Step1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step2 d.dual A d.dual A d.coevDual ≪≫
          hsRAfG14Step3 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step4 d.dual A d.dual A d.coevDual).hom ≫
          (hsRAfG14Dict4 d.dual A d.dual A d.coevDual).hom =
        (hsRAfG14Dict0 d.dual A d.dual A d.coevDual).hom ≫
          (hsRAfG14Eng1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Eng2 d.dual A d.dual A d.coevDual ≪≫
            hsRAfG14Eng3 d.dual A d.dual A d.coevDual).hom) :
    (hsRCHandStep1 d M N P ≪≫ hsRCHandStep2 d M N P ≪≫ hsRCHandStep3 d M N P ≪≫ hsRCHandStep4 d M N P).hom ≫
        (hsRCDict4 d M N P).hom =
      (hsRCDict0 d M N P).hom ≫ (hsRCStep1 d M N P ≪≫ hsRCStep2 d M N P ≪≫ hsRCStep3 d M N P).hom := by
  have step := hsRAf_rungSuf (hsRAfCPreIso d) (hsRAfC13C4 d N P) (hsRAfC14Eta d M) (hsRAfC14SufIso0 d M) (hsRAfC14SufIso4 d M)
    (hsRAfC14Kappa d M) (hsRAfC14_core d M G)
  rw [hsRCHandStep1_eq, hsRCHandStep2_eq, hsRCHandStep3_eq, hsRCHandStep4_eq, hsRCDict0_eq, hsRCDict4_eq', hsRCSteps123_eq]
  calc _ = (⊗𝟙 : hsRCHand0 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC14SufH0 d M)).hom ≫
        (hsRAfCPreH d ◁ (hsRAfC13s4 d N P ◁ hsRAfC14Eta d M) ≫
          (hsRAfCPreIso d).hom ▷ (hsRAfC13s4 d N P ≫ hsRAfC14SufH4 d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC13C4 d N P).hom ▷ hsRAfC14SufH4 d M) ≫
          hsRAfCPreE d ◁ (hsRAfC13t3 d N P ◁ (hsRAfC14SufIso4 d M).hom)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC14SufE3 d M) ≅ hsRCWord3 d M N P).hom := by
        simp only [hsRAfC14Eta, hsRAfG14Step1, hsRAfG14Step2, hsRAfG14Step3, hsRAfG14Step4, bicategoricalIsoComp, Iso.trans_hom,
          Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
          Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand0 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC14SufH0 d M)).hom ≫
        ((hsRAfCPreIso d).hom ▷ (hsRAfC13s4 d N P ≫ hsRAfC14SufH0 d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC13C4 d N P).hom ▷ hsRAfC14SufH0 d M) ≫
          hsRAfCPreE d ◁ (hsRAfC13t3 d N P ◁ (hsRAfC14SufIso0 d M).hom) ≫
          hsRAfCPreE d ◁ (hsRAfC13t3 d N P ◁ hsRAfC14Kappa d M)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t3 d N P ≫ hsRAfC14SufE3 d M) ≅ hsRCWord3 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [hsRAfC14Kappa, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
          Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end C14

section ByDef

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

theorem hsR_Ck15' :
    (hsRCHandStep1 d M N P ≪≫ hsRCHandStep2 d M N P ≪≫ hsRCHandStep3 d M N P).hom ≫ (hsRCDict3 d M N P).hom =
      (hsRCDict0 d M N P).hom := by
  simp only [hsRCDict3, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

theorem hsR_Ck11' :
    (hsRCHandStep6 d M N P ≪≫ hsRCHandStep7 d M N P).hom ≫ (hsRCDict7 d M N P).hom =
      (hsRCDict5 d M N P).hom := by
  simp only [hsRCDict7, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

theorem hsR_Ck8' :
    (hsRCHandStep9 d M N P ≪≫ hsRCHandStep10 d M N P).hom ≫ (hsRCDict10 d M N P).hom =
      (hsRCDict8 d M N P).hom := by
  simp only [hsRCDict10, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

theorem hsR_Ck2' :
    (hsRCHandStep16 d M N P).hom ≫ (hsRCDict16 d M N P).hom =
      (hsRCDict15 d M N P).hom := by
  simp only [hsRCDict16, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

end ByDef

/-- Rows k17⁻¹, k16⁻¹, k15⁻¹ (`leftTwoUnitorAssocInv⁻¹`, `k16Mirror⁻¹`, `pentagonInvPairMirror⁻¹`: the sink `C*_2` and the slot re-bracketed from `(C*_2 ⊗ U_X) ⊙ L_X` towards the `− ⊗ U_{A*}` form): bookkeeping, no engine move (`hsRCDict3` is these rows backwards then `hsRCDict0`). -/
theorem hsR_Ck15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep1 d M N P ≪≫ hsRCHandStep2 d M N P ≪≫ hsRCHandStep3 d M N P).hom ≫ (hsRCDict3 d M N P).hom =
      (hsRCDict0 d M N P).hom := by
  simp only [hsRCDict3, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

/-- Row k14⁻¹ from the generic statement `hsRAfGen_sinkBackCross` at `(A*, A, A*, A, C*_2)`. -/
theorem hsR_Ck14_of_sinkBackCross (d : TwoDualizableData A) (M N P : A ⟶ A)
    (G : (hsRAfG14Step1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step2 d.dual A d.dual A d.coevDual ≪≫
          hsRAfG14Step3 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Step4 d.dual A d.dual A d.coevDual).hom ≫
          (hsRAfG14Dict4 d.dual A d.dual A d.coevDual).hom =
        (hsRAfG14Dict0 d.dual A d.dual A d.coevDual).hom ≫
          (hsRAfG14Eng1 d.dual A d.dual A d.coevDual ≪≫ hsRAfG14Eng2 d.dual A d.dual A d.coevDual ≪≫
            hsRAfG14Eng3 d.dual A d.dual A d.coevDual).hom) :
    (hsRCHandStep4 d M N P).hom ≫ (hsRCDict4 d M N P).hom =
      (hsRCDict3 d M N P).hom ≫ (hsRCStep1 d M N P ≪≫ hsRCStep2 d M N P ≪≫ hsRCStep3 d M N P).hom := by
  have h := hsRAfC14_four d M N P G
  simp only [Iso.trans_hom, Category.assoc] at h ⊢
  simp only [hsRCDict3, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

/-- Row k14⁻¹ (`(k14Mirror)⁻¹`: the sink `C*_2` with its unitor and associator back across `b_{A*, A ⊗ (A* ⊗ A)}`, the bundle shrinking to `eyA`) read as the engine's hexagon split of `cyc2`, the swap of `C2` past `⟦e8A* ▷ eyA⟧` and the slide back under `e8A*` (`hsRCStep1`-`hsRCStep3`). Proof (the mirror of the left's `hsL_C7`): `k14Mirror` is the pseudonaturality of `b` at `(U_{A*}, a• ⊙ (C*_2 ⊗ U) ⊙ L)`; after the hexagon split it is the slide law `slideUnderT` (NecklaceSlotMoves) with the box-free swap `sinkBottomPast`; the dictionaries contribute `tensorLeftComp₃` on the sink and the common prefix. The content is the generic `hsRAfGen_sinkBackCross` (Support.C, proved) at `(A*, A, A*, A, C*_2)`: `hsR_Ck14_of_sinkBackCross` below derives this rung from it (the prefix pieces and the box pieces of the dictionaries are common to `hsRCDict0` and `hsRCDict4`, `hsRAf_rungSuf`). -/
theorem hsR_Ck14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep4 d M N P).hom ≫ (hsRCDict4 d M N P).hom =
      (hsRCDict3 d M N P).hom ≫ (hsRCStep1 d M N P ≪≫ hsRCStep2 d M N P ≪≫ hsRCStep3 d M N P).hom := by
  exact hsR_Ck14_of_sinkBackCross d M N P (hsRAfGen_sinkBackCross d.dual A d.dual A d.coevDual)

/-- Row k13⁻¹ (`(blockUnitMerge (U ⊗ P) (U ⊗ N))⁻¹`: the box block split with `P` first) read as the engine's swap `P` past `N` (`hsRCStep4`). Proof: `blockInterchange = unitBlockMerge ≪≫ blockUnitMerge.symm` — the dictionary before splits the block in the engine's order `N, P` (`unitBlockMerge⁻¹`), the hand row in the order `P, N`; moved past the associator by `k8°`, `k12°` on both sides (the mirror of the left's `hsL_C8`). -/
theorem hsR_Ck13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep5 d M N P).hom ≫ (hsRCDict5 d M N P).hom =
      (hsRCDict4 d M N P).hom ≫ (hsRCStep4 d M N P).hom := by
  have step := hsRAf_rung3 (hsRAfCPreIso d) (hsRAfC13Eta d N P) (hsRAfC13C4 d N P) (hsRAfC13C5 d N P) (hsRAfC13Kappa d N P)
    (hsRAfC13_core d N P) (hsRAfC13SufIso d M)
  rw [hsRCHandStep5_eq, hsRCDict4_eq, hsRCDict5_eq, hsRCStep4_eq]
  calc _ = (⊗𝟙 : hsRCHand4 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M)).hom ≫
        (hsRAfCPreH d ◁ (hsRAfC13Eta d N P ▷ hsRAfC13Suf d M) ≫
          (hsRAfCPreIso d).hom ▷ (hsRAfC13s5 d N P ≫ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC13C5 d N P).hom ▷ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ (hsRAfC13t4 d N P ◁ (hsRAfC13SufIso d M).hom)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t4 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord4 d M N P).hom := by
        simp only [hsRAfC13Eta, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand4 d M N P ≅ hsRAfCPreH d ≫ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M)).hom ≫
        ((hsRAfCPreIso d).hom ▷ (hsRAfC13s4 d N P ≫ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ ((hsRAfC13C4 d N P).hom ▷ hsRAfC13Suf d M) ≫
          hsRAfCPreE d ◁ (hsRAfC13t3 d N P ◁ (hsRAfC13SufIso d M).hom) ≫
          hsRAfCPreE d ◁ (hsRAfC13Kappa d N P ▷ hsRAfC13SufE d M)) ≫
        (⊗𝟙 : hsRAfCPreE d ≫ (hsRAfC13t4 d N P ≫ hsRAfC13SufE d M) ≅ hsRCWord4 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

/-- Rows k12⁻¹, k11⁻¹ (`k12Mirror⁻¹`, `k11Mirror⁻¹`: `N` past the associators): bookkeeping, no engine move (`hsRCDict7` is these rows backwards then `hsRCDict5`). -/
theorem hsR_Ck11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep6 d M N P ≪≫ hsRCHandStep7 d M N P).hom ≫ (hsRCDict7 d M N P).hom =
      (hsRCDict5 d M N P).hom := by
  simp only [hsRCDict7, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

/-- Row k10⁻¹ (`(k10Mirror)⁻¹`: the box `N` past the sink `C*_2 ⊗ U_A` under `U_{A*}`) read as the engine's swap `C2` past `N` (`hsRCStep5`). Proof: `k10Mirror` is `blockInterchange (C*_2) N` under `𝟙 A*` (`tlComp₂₂`), the engine's `sinkBottomPast`-type swap is the same interchange; the dictionaries' `k9°` piece moves `N` past the unitor on both sides (the mirror of the left's `hsL_C11`). -/
theorem hsR_Ck10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep8 d M N P).hom ≫ (hsRCDict8 d M N P).hom =
      (hsRCDict7 d M N P).hom ≫ (hsRCStep5 d M N P).hom := by
  have h := hsRAfC10_three d M N P
  simp only [Iso.trans_hom, Category.assoc] at h
  simp only [hsRCDict7, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

/-- Rows k9⁻¹, k8⁻¹ (`k9Mirror⁻¹`, `k8Mirror⁻¹`): bookkeeping, no engine move (`hsRCDict10` is these rows backwards then `hsRCDict8`). -/
theorem hsR_Ck8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep9 d M N P ≪≫ hsRCHandStep10 d M N P).hom ≫ (hsRCDict10 d M N P).hom =
      (hsRCDict8 d M N P).hom := by
  simp only [hsRCDict10, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

/-- Rows k7⁻¹-k4⁻¹ (`(blockUnitMerge E* E*)⁻¹`, `k6Mirror⁻¹`, `k5Mirror⁻¹`, `runitInvTensor⁻¹`: the source block `E*_y ⊗ E*_8` split, `E*_8` first, `E*_y` on top after `R•_A`) read as the engine's swap `E8` past `Ey` (`srcEmptyPast`, `hsRCStep6`). Proof (the mirror of the left's `hsL_C18`): the dictionary before writes the block with `E8` at the bottom (`unitBlockMerge⁻¹`, `lunitInvNat`), the hand rows with `E8` first and `Ey` on top (`blockUnitMerge⁻¹`, `k5°`, `k6°`, `k4°`); their difference is the interchange of the two sources, which is the engine's `srcEmptyPast` brick; the rest is coherence of unitors and associators (`bicategory`). -/
theorem hsR_Ck4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep11 d M N P ≪≫ hsRCHandStep12 d M N P ≪≫ hsRCHandStep13 d M N P ≪≫ hsRCHandStep14 d M N P).hom ≫ (hsRCDict14 d M N P).hom =
      (hsRCDict10 d M N P).hom ≫ (hsRCStep6 d M N P).hom := by
  have h := hsRAfC4_six d M N P
  simp only [Iso.trans_hom, Category.assoc] at h ⊢
  simp only [hsRCDict10, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

/-- Row k3⁻¹ (`(k3Mirror)⁻¹`: the box `P ⊗ U_I` past the source `U_A ⊗ E*_y` under `U_{A*}`) read as the engine's `P` past the top source `Ey` (`runitInvNaturality`, `blockInterchange`, `hsRCStep7`). Proof: `k3Mirror` is `blockInterchange P E*_y` under `𝟙 A*`; the engine's `top_src_top_box` cell is `runitInvNaturality P` followed by the same interchange; the dictionaries' `k2°` piece supplies the `runitInv` naturality on the hand side (the mirror of the left's `hsL_C18`'s `k3⁻¹` part). -/
theorem hsR_Ck3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep15 d M N P).hom ≫ (hsRCDict15 d M N P).hom =
      (hsRCDict14 d M N P).hom ≫ (hsRCStep7 d M N P).hom := by
  have step := hsRAf_rung2 d.evDual (hsRAfC3Eta d P) (hsRAfC3C14 d P) (hsRAfC3C15 d P) (hsRAfC3Kappa d P) (hsRAfC3_core' d P)
    (hsRAfC3SufIso d M N)
  rw [hsRCHandStep15_eq, hsRCDict14_eq, hsRCDict15_eq, hsRCStep7_eq]
  calc _ = (⊗𝟙 : hsRCHand14 d M N P ≅ d.evDual ≫ (hsRAfC3s14 d P ≫ hsRAfC3Suf d M N)).hom ≫
        (d.evDual ◁ (hsRAfC3Eta d P ▷ hsRAfC3Suf d M N) ≫ d.evDual ◁ ((hsRAfC3C15 d P).hom ▷ hsRAfC3Suf d M N) ≫
          d.evDual ◁ (hsRAfC3t7 d P ◁ (hsRAfC3SufIso d M N).hom)) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t7 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord7 d M N P).hom := by
        simp only [hsRAfC3Eta, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom,
          Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = (⊗𝟙 : hsRCHand14 d M N P ≅ d.evDual ≫ (hsRAfC3s14 d P ≫ hsRAfC3Suf d M N)).hom ≫
        (d.evDual ◁ ((hsRAfC3C14 d P).hom ▷ hsRAfC3Suf d M N) ≫ d.evDual ◁ (hsRAfC3t6 d P ◁ (hsRAfC3SufIso d M N).hom) ≫
          d.evDual ◁ (hsRAfC3Kappa d P ▷ hsRAfC3SufE d M N)) ≫
        (⊗𝟙 : d.evDual ≫ (hsRAfC3t7 d P ≫ hsRAfC3SufE d M N) ≅ hsRCWord7 d M N P).hom := by rw [step]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id]
        bicategory

/-- Row k2⁻¹ (`(k2Mirror)⁻¹`: `P` past `R•_A` under `U_{A*}`): bookkeeping, no engine move (`hsRCDict16` is this row backwards then `hsRCDict15`). -/
theorem hsR_Ck2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep16 d M N P).hom ≫ (hsRCDict16 d M N P).hom =
      (hsRCDict15 d M N P).hom := by
  simp only [hsRCDict16, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Row k1⁻¹ (`(k1Mirror)⁻¹`: the seven whiskered factors merged into `U ⊗ (P ⊙ T' ⊙ N)`, the pair `(E*_y, C*_2)` closed into the triangle `T' = dU.T` on `pA`) read as the engine's `triangle_close_top` into `d.TStar` (`hsRCStep8`), the carried `T'` read as `T*_A` by `pentRTStar` in the dictionary after. Proof: `k1Mirror` is `tensorLeftComp` seven-fold (the tensorators merging `U ⊗ −` factors); the engine's cell is the unfolding `d.TStar ≅ (R•_A ⊙ (U_A ⊗ E*)) ⊙ (a• ⊙ (C* ⊗ U_A) ⊙ L_A)` (`α_` twice) under `tlComp₁₂`; `pentRTStar : dU.T ≅ d.TStar` is `bicategoricalIso` of the same two words, so the square is the coherence of `tensorLeftComp` with the associators (the mirror of the left's `hsL_C20`). -/
theorem hsR_Ck1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep17 d M N P).hom ≫ (hsRCDict17 d M N P).hom =
      (hsRCDict16 d M N P).hom ≫ (hsRCStep8 d M N P).hom := by
  have h := hsRAfC1_two d M N P
  simp only [Iso.trans_hom, Category.assoc] at h
  simp only [hsRCDict16, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← h]
  simp only [Iso.inv_hom_id_assoc]

/-- Block C' as a whole from its rungs, with row k14⁻¹ (awaiting `hsRAfGen_sinkBackCross`) as a hypothesis with its exact statement. -/
theorem hsR_C_of_Ck14 (d : TwoDualizableData A) (M N P : A ⟶ A)
    (h14 : (hsRCHandStep4 d M N P).hom ≫ (hsRCDict4 d M N P).hom =
      (hsRCDict3 d M N P).hom ≫ (hsRCStep1 d M N P ≪≫ hsRCStep2 d M N P ≪≫ hsRCStep3 d M N P).hom) :
    (hsRCHandStep1 d M N P ≪≫ hsRCHandStep2 d M N P ≪≫ hsRCHandStep3 d M N P ≪≫ hsRCHandStep4 d M N P ≪≫ hsRCHandStep5 d M N P ≪≫
        hsRCHandStep6 d M N P ≪≫ hsRCHandStep7 d M N P ≪≫ hsRCHandStep8 d M N P ≪≫ hsRCHandStep9 d M N P ≪≫ hsRCHandStep10 d M N P ≪≫
        hsRCHandStep11 d M N P ≪≫ hsRCHandStep12 d M N P ≪≫ hsRCHandStep13 d M N P ≪≫ hsRCHandStep14 d M N P ≪≫ hsRCHandStep15 d M N P ≪≫
        hsRCHandStep16 d M N P ≪≫ hsRCHandStep17 d M N P).hom ≫ (hsRCDict17 d M N P).hom =
      (hsRCDict0 d M N P).hom ≫ (hsRC d M N P).hom := by
  have h15 := hsR_Ck15 d M N P
  have h13 := hsR_Ck13 d M N P
  have h11 := hsR_Ck11 d M N P
  have h10 := hsR_Ck10 d M N P
  have h8 := hsR_Ck8 d M N P
  have h4 := hsR_Ck4 d M N P
  have h3 := hsR_Ck3 d M N P
  have h2 := hsR_Ck2 d M N P
  have h1 := hsR_Ck1 d M N P
  simp only [Iso.trans_hom, Category.assoc] at h15 h14 h13 h11 h10 h8 h4 h3 h2 h1 ⊢
  simp only [hsRC, Iso.trans_hom, Category.assoc]
  rw [h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h8, reassoc_of% h10, reassoc_of% h11, reassoc_of% h13,
    reassoc_of% h14, reassoc_of% h15]

/-- Block C' as a whole (rows k17⁻¹-k1⁻¹) through the dictionaries at both ends. From the rungs: `hsR_C_of_Ck14` proves it with row k14⁻¹ as a hypothesis (its exact statement). -/
theorem hsR_C (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCHandStep1 d M N P ≪≫ hsRCHandStep2 d M N P ≪≫ hsRCHandStep3 d M N P ≪≫ hsRCHandStep4 d M N P ≪≫ hsRCHandStep5 d M N P ≪≫ hsRCHandStep6 d M N P ≪≫ hsRCHandStep7 d M N P ≪≫ hsRCHandStep8 d M N P ≪≫ hsRCHandStep9 d M N P ≪≫ hsRCHandStep10 d M N P ≪≫ hsRCHandStep11 d M N P ≪≫ hsRCHandStep12 d M N P ≪≫ hsRCHandStep13 d M N P ≪≫ hsRCHandStep14 d M N P ≪≫ hsRCHandStep15 d M N P ≪≫ hsRCHandStep16 d M N P ≪≫ hsRCHandStep17 d M N P).hom ≫ (hsRCDict17 d M N P).hom =
      (hsRCDict0 d M N P).hom ≫ (hsRC d M N P).hom := by
  exact hsR_C_of_Ck14 d M N P (hsR_Ck14 d M N P)

end

end TwoDualizableData

end Cattrace
