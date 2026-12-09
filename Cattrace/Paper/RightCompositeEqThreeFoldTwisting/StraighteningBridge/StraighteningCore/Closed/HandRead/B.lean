import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.B
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.B
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.A

/-!
# Part H' (phase RB): the hand words of the blocks B1'-B4' and the cells whiskered into them

RIGHT_HAND.md §1.1 rows B1'-B4' (`b_{(C*_2,𝟙)}⁻¹`, `u_X`, `(k19°)⁻¹`, `(k18°)⁻¹`), the dictionaries to `HandStage.B` and the reading lemmas `hsR_B*`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The hand word before the blocks B1'-B4' (= `hsRAHand23`, the word after block A'). -/
abbrev hsRBHand0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- The hand word after row B1. -/
abbrev hsRBHand1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (braid (unitObj B) (A ⊗ d.dual)) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row B1: `(braidNat d.upperShadowDatum.ev (𝟙 (A ⊗ d.dual))).symm` (block B1': `b_{(C*_2, Z)}⁻¹` at `Z = 𝟙 X`), whiskered into the word (factors 8..9). -/
noncomputable def hsRBHandStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand0 d M N P ≅ hsRBHand1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat d.upperShadowDatum.ev (𝟙 (A ⊗ d.dual))).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))

/-- The hand word after row B2. -/
abbrev hsRBHand2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row B2: `braidUnitUIso (A ⊗ d.dual)` (block B2': the braiding–unit law `u_X`), whiskered into the word (factors 9..10). -/
noncomputable def hsRBHandStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand1 d M N P ≅ hsRBHand2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (braidUnitUIso (A ⊗ d.dual)) _))))))))))

/-- The hand word after row B3. -/
abbrev hsRBHand3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row B3: `(blockUnitMerge d.upperShadowDatum.ev (𝟙 (A ⊗ d.dual))).symm` (block B3': `(k19°)⁻¹`, the tensorator at the unit slot), whiskered into the word (factor 8). -/
noncomputable def hsRBHandStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand2 d M N P ≅ hsRBHand3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((blockUnitMerge d.upperShadowDatum.ev (𝟙 (A ⊗ d.dual))).symm) _ ≪≫ ((α_ _ _ _).symm).symm)))))))))

/-- The hand word after row B4. -/
abbrev hsRBHand4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  (runitInv (unitObj B)) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Row B4: `lunitNat (𝟙 (A ⊗ d.dual))` (block B4': `(k18°)⁻¹`, `L_{(𝟙 X)}`), whiskered into the word (factors 9..10). -/
noncomputable def hsRBHandStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand3 d M N P ≅ hsRBHand4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (lunitNat (𝟙 (A ⊗ d.dual))) _ ≪≫ ((α_ _ _ _).symm).symm))))))))))

/-- Bookkeeping between the hand's braid segment after row B4 and the engine's crossing events (`rebr`: coherence words with the same positioned braidings). -/
noncomputable def hsRBRebr0 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))) ≅
      (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- The dictionary before the blocks B1'-B4' (`hsRBHand0 = hsRAHand23`): the end dictionary of block A' (`hsRADict23`) regenerated. -/
noncomputable def hsRBDict0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand0 d M N P ≅ hsRBWord0 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual) ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit d.dual A (d.dual ⊗ A)) ((assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso ((unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) ((assoc d.dual A (d.dual ⊗ A)) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N))) (whiskerRightIso (hsRK8 d P) ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assocInv d.dual A (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit A d.dual (A ⊗ d.dual)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))) (whiskerRightIso (hsRBRebr0 d M N P) ((assocInv A d.dual (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerRightIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (tensorIdLeft A d.dual d.coevDual).symm ≪≫ (assocInvNat (𝟙 A) (𝟙 d.dual) d.coevDual).symm) ((runit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coevDual))) (whiskerRightIso (rightTwoUnitorAssocInv A d.dual) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (((lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))))) (whiskerRightIso (tensorLeftComp A (𝟙 d.dual ⊗ₘ d.coevDual) (runit d.dual)) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row B2 (`hsRBHand2`) to the engine word `hsRBWord3` (bookkeeping only). -/
noncomputable def hsRBDict2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand2 d M N P ≅ hsRBWord3 d M N P :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((runitInv (unitObj B))) (whiskerRightIso ((unitBlockMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerRightIso (whiskerRightIso Swallowtail.lunitInvIsoRunitInv.symm (𝟙 (unitObj B) ⊗ₘ d.evDual) ≪≫ DualPair.lunitInvNat d.evDual) ((d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ (assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso ((unitBlockMerge (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N)).symm) ((assoc d.dual A (d.dual ⊗ A)) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ N))) (whiskerRightIso (hsRK8 d P) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫
    whiskerLeftIso (d.evDual ≫ (lunitInv (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A))) (whiskerRightIso (hsRK12 d N) ((𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ (assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (assocInv A d.dual (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- The dictionary from the hand word after row B3 (`hsRBHand3`) to the engine word `hsRBWord3` (bookkeeping only). -/
noncomputable def hsRBDict3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand3 d M N P ≅ hsRBWord3 d M N P :=
  (hsRBHandStep3 d M N P).symm ≪≫ hsRBDict2 d M N P

/-- The dictionary from the hand word after row B4 (`hsRBHand4`) to the engine word `hsRBWord3` (bookkeeping only). -/
noncomputable def hsRBDict4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand4 d M N P ≅ hsRBWord3 d M N P :=
  (hsRBHandStep4 d M N P).symm ≪≫ hsRBDict3 d M N P

/-- The hand word before B1' regrouped as prefix, window, suffix. -/
def hsRBGlueH0 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand0 d M N P ≅ hsRBPre d M N P ≫ hsRGenAbsorbW0 A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P :=
  ((α_ (runitInv (unitObj B)) ((d.evDual ⊗ₘ d.evDual) ≫ (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (runitInv (unitObj B)) (α_ (d.evDual ⊗ₘ d.evDual) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (α_ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) (α_ (assoc d.dual A (d.dual ⊗ A)) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A)) (α_ (braid d.dual (A ⊗ (d.dual ⊗ A))) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) (α_ (assoc A (d.dual ⊗ A) d.dual) (𝟙 A ⊗ₘ assoc d.dual A d.dual) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual) (α_ (assocInv A d.dual (A ⊗ d.dual)) ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual)))) ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev)) ≪≫ (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ (braid (A ⊗ d.dual) (A ⊗ d.dual)) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ (runit (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev)) ≪≫ (whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual)) (α_ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runit (A ⊗ d.dual)) ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev)) ≪≫ (Iso.refl _)))))))))))))))))))).symm
/-- The hand word after B2' regrouped as prefix, window, suffix. -/
def hsRBGlueH2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRBHand2 d M N P ≅ hsRBPre d M N P ≫ hsRGenAbsorbW1 A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P :=
  ((α_ (runitInv (unitObj B)) ((d.evDual ⊗ₘ d.evDual) ≫ (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (runitInv (unitObj B)) (α_ (d.evDual ⊗ₘ d.evDual) (((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (d.evDual ⊗ₘ d.evDual) (α_ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) ((assoc d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso ((𝟙 d.dual ⊗ₘ P) ⊗ₘ (𝟙 d.dual ⊗ₘ N)) (α_ (assoc d.dual A (d.dual ⊗ A)) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (assoc d.dual A (d.dual ⊗ A)) (α_ (braid d.dual (A ⊗ (d.dual ⊗ A))) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) (α_ (assoc A (d.dual ⊗ A) d.dual) (𝟙 A ⊗ₘ assoc d.dual A d.dual) (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev))) ≪≫ (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A d.dual) (α_ (assocInv A d.dual (A ⊗ d.dual)) ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (lunit (A ⊗ d.dual))) ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev)) ≪≫ (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) (lunit (A ⊗ d.dual)) ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ d.ev)) ≪≫ (Iso.refl _)))))))))))))))))).symm
/-- The `rebr` of `hsRBDict0` written out: the counit of `a_{A*,A,W}` on the inserted `a•` and the hand's `a`, the regrouping of the
braid segment into the engine's two crossing events. -/
theorem hsRBRebr0_hom (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRBRebr0 d M N P).hom = ((((α_ (assocInv d.dual A (d.dual ⊗ A)) (assoc d.dual A (d.dual ⊗ A)) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))))))).symm ≪≫ ((whiskerRightIso (assocCounit d.dual A (d.dual ⊗ A)) ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≪≫ ((λ_ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≪≫ (((α_ (braid d.dual (A ⊗ (d.dual ⊗ A))) ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual))) (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (whiskerLeftIso (braid d.dual (A ⊗ (d.dual ⊗ A))) ((α_ (assoc A (d.dual ⊗ A) d.dual) (𝟙 A ⊗ₘ (assoc d.dual A d.dual)) (((assocInv A d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≪≫ (whiskerLeftIso (assoc A (d.dual ⊗ A) d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (assoc d.dual A d.dual)) ((α_ (assocInv A d.dual (A ⊗ d.dual)) (braid (A ⊗ d.dual) (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ d.dual)) (Iso.refl (assoc A d.dual (A ⊗ d.dual)))))))))))).symm)))).hom :=
  congrArg Iso.hom (rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))) (Cell.trans (Cell.compR (Cell.assocCounit (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Cell.trans (Cell.idComp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))))) (Cell.symm (Cell.trans (Cell.compAssoc (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Cell.compL (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Cell.compL (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Cell.compL (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Cell.compL (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.compL (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Cell.refl (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))))))))))) _)

/-- `hsRBDict2` factored through the prefix conversion and the regroupings. -/
theorem hsRBDict2_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRBDict2 d M N P =
      hsRBGlueH2 d M N P ≪≫ whiskerRightIso (hsRBPreIso d M N P) (hsRGenAbsorbW1 A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P) ≪≫ hsRBGlueE3 d M N P := by
  ext
  simp only [hsRBDict2, hsRBGlueH2, hsRBGlueE3, hsRBPreIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- `hsRBDict0` factored through the prefix conversion (in two parts, the unit of `a_{A*,A,W}` and its cancellation), the window
conversion (in two parts, the unit of `a_{A,A*,X}` and the sink pieces) and the regroupings, in the order of its pieces. -/
theorem hsRBDict0_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    hsRBDict0 d M N P =
      hsRBGlueH0 d M N P ≪≫ whiskerRightIso (hsRBPreIsoU1 d M N P) (hsRGenAbsorbW0 A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P) ≪≫
        whiskerLeftIso (hsRBPreMid d M N P) (whiskerRightIso (hsRGenAbsorbConv1 A d.dual A d.dual d.coevDual) (hsRBSuf d M N P)) ≪≫
        whiskerRightIso (hsRBPreIsoU2 d M N P) (hsRGenAbsorbWMid A d.dual A d.dual d.coevDual ≫ hsRBSuf d M N P) ≪≫
        whiskerLeftIso (hsRBPreE d M N P) (whiskerRightIso (hsRGenAbsorbConv2 A d.dual A d.dual d.coevDual) (hsRBSuf d M N P)) ≪≫ hsRBGlueE0 d M N P := by
  ext
  simp only [hsRBDict0, hsRBGlueH0, hsRBGlueE0, hsRBPreIsoU1, hsRBPreIsoU2, hsRGenAbsorbConv1, hsRGenAbsorbConv2, hsRBRebr0_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The hand half of the rung: the hand steps B1', B2' whiskered into the word are the window cell `hsRGenAbsorbHand` in the frame. -/
theorem hsRBHandHalf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep1 d M N P ≪≫ hsRBHandStep2 d M N P).hom ≫ (hsRBGlueH2 d M N P).hom =
      (hsRBGlueH0 d M N P).hom ≫ hsRBPre d M N P ◁ ((hsRGenAbsorbHand A d.dual A d.dual d.coevDual).hom ▷ hsRBSuf d M N P) := by
  have e1 : hsRBHandStep1 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((braidNat d.coevDual (𝟙 (A ⊗ d.dual))).symm) _ ≪≫ ((α_ _ _ _).symm).symm))))))))) := rfl
  simp only [e1, hsRBHandStep2, hsRBGlueH0, hsRBGlueH2, hsRGenAbsorbHand, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- The engine half of the rung: the engine steps whiskered into the word are the window cell `hsRGenAbsorbEng` in the frame. -/
theorem hsRBEngHalf (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBGlueE0 d M N P).hom ≫ (hsRBStep1 d M N P ≪≫ hsRBStep2 d M N P ≪≫ hsRBStep3 d M N P).hom =
      hsRBPreE d M N P ◁ ((hsRGenAbsorbEng A d.dual A d.dual d.coevDual).hom ▷ hsRBSuf d M N P) ≫ (hsRBGlueE3 d M N P).hom := by
  simp only [hsRBStep1, hsRBStep2, hsRBStep3, hsRBAux1_hom, hsRBAux2_hom, hsRBGlueE0, hsRBGlueE3, hsRGenAbsorbEng, hsRGenAbsorbC1, tlComp₁₂,
    tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, bicategoricalIsoComp, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Rows B1', B2' (`(braidNat C*_2 (𝟙 X))⁻¹`: the sink and the unit slot across `b_{X,X}`, both bundles dying; `u_X : b_{I,X} ⊙ R_X ≅ L_X`) read as the engine's hexagon split of `bs2 = ⟦(pA eyA*) ▷ (eyA e8A*)⟧` and the two slides of `C2` backwards (`hsRBStep1`-`hsRBStep3`); the unit strand's crossing `b_{I,X}` is not an event. Proof (the mirror of the left's `hsL_B4`): the pseudonaturality of `b` at `(C*_2, U_X)` is the composite of the two slide laws `slideOverTop`, `slideOverT` (NecklaceSlotMoves) after the hexagon split, and the braiding–unit law `u_X` absorbs `b_{I,X}`; the dictionaries' pieces are the common tensorators and `rebr`s. -/
theorem hsR_B2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep1 d M N P ≪≫ hsRBHandStep2 d M N P).hom ≫ (hsRBDict2 d M N P).hom =
      (hsRBDict0 d M N P).hom ≫ (hsRBStep1 d M N P ≪≫ hsRBStep2 d M N P ≪≫ hsRBStep3 d M N P).hom := by
  have hH := hsRBHandHalf d M N P
  have hE := hsRBEngHalf d M N P
  have hC := congrArg Iso.hom (hsRGen_sinkAbsorbCross A d.dual A d.dual d.coevDual)
  have hZ := congrArg Iso.hom (hsRBPreIso_eq d M N P)
  rw [hsRBDict0_eq, hsRBDict2_eq]
  simp only [hsRGenAbsorbConv, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hH hE hC hZ ⊢
  rw [reassoc_of% hH, ← hZ, comp_whiskerRight, Category.assoc]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 3 4 => rw [whisker_exchange]
  rw [hC, comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← whisker_exchange]
  simp only [Category.assoc]
  rw [← hE]

/-- Row B3' (`(k19°)⁻¹ = (blockUnitMerge C*_2 (𝟙 X))⁻¹`): bookkeeping, no engine move (`hsRBDict3` is defined as this row backwards then `hsRBDict2`). -/
theorem hsR_B3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep3 d M N P).hom ≫ (hsRBDict3 d M N P).hom =
      (hsRBDict2 d M N P).hom := by
  simp only [hsRBDict3, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Row B4' (`(k18°)⁻¹ = lunitNat (𝟙 X)`): bookkeeping, no engine move (`hsRBDict4` is defined as this row backwards then `hsRBDict3`). -/
theorem hsR_B4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep4 d M N P).hom ≫ (hsRBDict4 d M N P).hom =
      (hsRBDict3 d M N P).hom := by
  simp only [hsRBDict4, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Blocks B1'-B4' as a whole through the dictionaries at both ends. -/
theorem hsR_B (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRBHandStep1 d M N P ≪≫ hsRBHandStep2 d M N P ≪≫ hsRBHandStep3 d M N P ≪≫ hsRBHandStep4 d M N P).hom ≫ (hsRBDict4 d M N P).hom =
      (hsRBDict0 d M N P).hom ≫ (hsRB d M N P).hom := by
  have h2 := hsR_B2 d M N P
  simp only [Iso.trans_hom, Category.assoc] at h2 ⊢
  simp only [hsRB, Iso.trans_hom, Category.assoc]
  rw [hsR_B4, hsR_B3, h2]

end

end TwoDualizableData

end Cattrace
