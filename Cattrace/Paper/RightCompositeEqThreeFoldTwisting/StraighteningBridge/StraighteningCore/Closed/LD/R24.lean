import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.C
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 24 (`hsRCStep6`, swap; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',24 ≫ ins_25 = ins_24 ≫ P_H'⁺,24` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl24LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 24 (`hsRCStep6`, swap): the two runs -/

/-- The word before ladder of right move 24 (`hsRCWord5`). -/
abbrev rcl24AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRCWord5 d M N P

/-- The word after step 1: `Ey, E8, P, C2, TStar, N, bp, M, b, E6`. -/
abbrev rcl24AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl24AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord0 d M N P ≅ rcl24AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))

/-- The word after step 2: `Ey, E8, P, C2, TStar, N, Tn, bp, M, b, E6`. -/
abbrev rcl24AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl24AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord1 d M N P ≅ rcl24AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))))

/-- The word after step 3: `Ey, E8, P, C2, Eb, Ca, N, Tn, bp, M, b, E6`. -/
abbrev rcl24AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl24AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord2 d M N P ≅ rcl24AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 4: `Ey, E8, P, C2, Eb, Ca, N, Cc, Ed, bp, M, b, E6`. -/
abbrev rcl24AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl24AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord3 d M N P ≅ rcl24AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _))))))))

/-- The word after ladder of right move 24 (`hsRCWord6`). -/
abbrev rcl24BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRCWord6 d M N P

/-- The word after step 1: `E8, Ey, P, C2, TStar, N, bp, M, b, E6`. -/
abbrev rcl24BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl24BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24BWord0 d M N P ≅ rcl24BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))

/-- The word after step 2: `E8, Ey, P, C2, TStar, N, Tn, bp, M, b, E6`. -/
abbrev rcl24BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl24BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24BWord1 d M N P ≅ rcl24BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))))

/-- The word after step 3: `E8, Ey, P, C2, Eb, Ca, N, Tn, bp, M, b, E6`. -/
abbrev rcl24BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl24BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24BWord2 d M N P ≅ rcl24BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 4: `E8, Ey, P, C2, Eb, Ca, N, Cc, Ed, bp, M, b, E6`. -/
abbrev rcl24BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl24BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24BWord3 d M N P ≅ rcl24BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _))))))))

/-- The run on the word before ladder of right move 24 (4 steps). -/
noncomputable def rcl24A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord5 d M N P ≅ rcl24AWord4 d M N P :=
  rcl24AStep1 d M N P ≪≫
    rcl24AStep2 d M N P ≪≫
    rcl24AStep3 d M N P ≪≫
    rcl24AStep4 d M N P

/-- The run on the word after ladder of right move 24 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl24B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord6 d M N P ≅ rcl24BWord4 d M N P :=
  rcl24BStep1 d M N P ≪≫
    rcl24BStep2 d M N P ≪≫
    rcl24BStep3 d M N P ≪≫
    rcl24BStep4 d M N P

/-- The move of ladder of right move 24 transported to the word after 1 steps of the run. -/
noncomputable def rcl24M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord1 d M N P ≅ rcl24BWord1 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.evDual) _ ≪≫ α_ _ _ _)

/-- The move of ladder of right move 24 transported to the word after 2 steps of the run. -/
noncomputable def rcl24M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord2 d M N P ≅ rcl24BWord2 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.evDual) _ ≪≫ α_ _ _ _)

/-- The move of ladder of right move 24 transported to the word after 3 steps of the run. -/
noncomputable def rcl24M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord3 d M N P ≅ rcl24BWord3 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.evDual) _ ≪≫ α_ _ _ _)

/-- The move of ladder of right move 24 transported to the word after 4 steps of the run. -/
noncomputable def rcl24M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl24AWord4 d M N P ≅ rcl24BWord4 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.evDual d.evDual) _ ≪≫ α_ _ _ _)

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl24Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCStep6 d M N P).hom ≫ (rcl24BStep1 d M N P).hom = (rcl24AStep1 d M N P).hom ≫ (rcl24M1 d M N P).hom := by
  simp only [hsRCStep6, rcl24BStep1, rcl24AStep1, rcl24M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl24Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl24M1 d M N P).hom ≫ (rcl24BStep2 d M N P).hom = (rcl24AStep2 d M N P).hom ≫ (rcl24M2 d M N P).hom := by
  simp only [rcl24M1, rcl24BStep2, rcl24AStep2, rcl24M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl24Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl24M2 d M N P).hom ≫ (rcl24BStep3 d M N P).hom = (rcl24AStep3 d M N P).hom ≫ (rcl24M3 d M N P).hom := by
  simp only [rcl24M2, rcl24BStep3, rcl24AStep3, rcl24M3, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl24Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl24M3 d M N P).hom ≫ (rcl24BStep4 d M N P).hom = (rcl24AStep4 d M N P).hom ≫ (rcl24M4 d M N P).hom := by
  simp only [rcl24M3, rcl24BStep4, rcl24AStep4, rcl24M4, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact congrArg (fun z => z) (dtExch22 _ _)

/-- **(LD), transport part, for ladder of right move 24**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl24M4`). -/
theorem rcl24LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRCStep6 d M N P).hom ≫ (rcl24B d M N P).hom = (rcl24A d M N P).hom ≫ (rcl24M4 d M N P).hom := by
  simp only [rcl24A, rcl24B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl24Sq1 d M N P, reassoc_of% rcl24Sq2 d M N P, reassoc_of% rcl24Sq3 d M N P, rcl24Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
