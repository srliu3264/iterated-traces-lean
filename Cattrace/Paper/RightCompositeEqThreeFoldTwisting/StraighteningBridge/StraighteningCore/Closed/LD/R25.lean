import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.C
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 25 (`hsRCStep7`, top_src_top_box; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',25 ≫ ins_26 = ins_25 ≫ P_H'⁺,25` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl25LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 25 (`hsRCStep7`, top_src_top_box): the two runs -/

/-- The word before ladder of right move 25 (`hsRCWord6`). -/
abbrev rcl25AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRCWord6 d M N P

/-- The word after step 1: `E8, Ey, P, C2, TStar, N, bp, M, b, E6`. -/
abbrev rcl25AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl25AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord0 d M N P ≅ rcl25AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))

/-- The word after step 2: `E8, Ey, P, C2, TStar, N, Tn, bp, M, b, E6`. -/
abbrev rcl25AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl25AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord1 d M N P ≅ rcl25AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))))

/-- The word after step 3: `E8, Ey, P, C2, Eb, Ca, N, Tn, bp, M, b, E6`. -/
abbrev rcl25AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl25AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord2 d M N P ≅ rcl25AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 4: `E8, Ey, P, C2, Eb, Ca, N, Cc, Ed, bp, M, b, E6`. -/
abbrev rcl25AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl25AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord3 d M N P ≅ rcl25AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _))))))))

/-- The word after ladder of right move 25 (`hsRCWord7`). -/
abbrev rcl25BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRCWord7 d M N P

/-- The word after step 1: `E8, P, Ey, C2, TStar, N, bp, M, b, E6`. -/
abbrev rcl25BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl25BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25BWord0 d M N P ≅ rcl25BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))

/-- The word after step 2: `E8, P, Ey, C2, TStar, N, Tn, bp, M, b, E6`. -/
abbrev rcl25BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl25BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25BWord1 d M N P ≅ rcl25BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))))

/-- The word after step 3: `E8, P, Ey, C2, Eb, Ca, N, Tn, bp, M, b, E6`. -/
abbrev rcl25BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl25BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25BWord2 d M N P ≅ rcl25BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 4: `E8, P, Ey, C2, Eb, Ca, N, Cc, Ed, bp, M, b, E6`. -/
abbrev rcl25BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl25BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25BWord3 d M N P ≅ rcl25BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _))))))))

/-- The run on the word before ladder of right move 25 (4 steps). -/
noncomputable def rcl25A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord6 d M N P ≅ rcl25AWord4 d M N P :=
  rcl25AStep1 d M N P ≪≫
    rcl25AStep2 d M N P ≪≫
    rcl25AStep3 d M N P ≪≫
    rcl25AStep4 d M N P

/-- The run on the word after ladder of right move 25 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl25B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRCWord7 d M N P ≅ rcl25BWord4 d M N P :=
  rcl25BStep1 d M N P ≪≫
    rcl25BStep2 d M N P ≪≫
    rcl25BStep3 d M N P ≪≫
    rcl25BStep4 d M N P

/-- The move of ladder of right move 25 transported to the word after 1 steps of the run. -/
noncomputable def rcl25M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord1 d M N P ≅ rcl25BWord1 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- The move of ladder of right move 25 transported to the word after 2 steps of the run. -/
noncomputable def rcl25M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord2 d M N P ≅ rcl25BWord2 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- The move of ladder of right move 25 transported to the word after 3 steps of the run. -/
noncomputable def rcl25M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord3 d M N P ≅ rcl25BWord3 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- The move of ladder of right move 25 transported to the word after 4 steps of the run. -/
noncomputable def rcl25M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl25AWord4 d M N P ≅ rcl25BWord4 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₂₂ d.dual ((α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality P) (𝟙 A ⊗ₘ d.evDual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (runitInv A) (blockInterchange P d.evDual).symm ≪≫ (α_ _ _ _).symm)).symm) _ ≪≫ α_ _ _ _))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl25Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRCStep7 d M N P).hom ≫ (rcl25BStep1 d M N P).hom = (rcl25AStep1 d M N P).hom ≫ (rcl25M1 d M N P).hom := by
  simp only [hsRCStep7, rcl25BStep1, rcl25AStep1, rcl25M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch22 _ _)

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl25Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M1 d M N P).hom ≫ (rcl25BStep2 d M N P).hom = (rcl25AStep2 d M N P).hom ≫ (rcl25M2 d M N P).hom := by
  simp only [rcl25M1, rcl25BStep2, rcl25AStep2, rcl25M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch22 _ _)

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl25Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M2 d M N P).hom ≫ (rcl25BStep3 d M N P).hom = (rcl25AStep3 d M N P).hom ≫ (rcl25M3 d M N P).hom := by
  simp only [rcl25M2, rcl25BStep3, rcl25AStep3, rcl25M3, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch22 _ _)

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl25Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl25M3 d M N P).hom ≫ (rcl25BStep4 d M N P).hom = (rcl25AStep4 d M N P).hom ≫ (rcl25M4 d M N P).hom := by
  simp only [rcl25M3, rcl25BStep4, rcl25AStep4, rcl25M4, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch22 _ _)

/-- **(LD), transport part, for ladder of right move 25**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl25M4`). -/
theorem rcl25LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRCStep7 d M N P).hom ≫ (rcl25B d M N P).hom = (rcl25A d M N P).hom ≫ (rcl25M4 d M N P).hom := by
  simp only [rcl25A, rcl25B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl25Sq1 d M N P, reassoc_of% rcl25Sq2 d M N P, reassoc_of% rcl25Sq3 d M N P, rcl25Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
