import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.D
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 27 (`hsRDStep1`, box_across_cross; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',27 ≫ ins_28 = ins_27 ≫ P_H'⁺,27` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl27LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 27 (`hsRDStep1`, box_across_cross): the two runs -/

/-- The word before ladder of right move 27 (`hsRDWord0`). -/
abbrev rcl27AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRDWord0 d M N P

/-- The word after step 1: `E8, P, Tstar, TStar, N, bp, M, b, E6`. -/
abbrev rcl27AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl27AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord0 d M N P ≅ rcl27AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))

/-- The word after step 2: `E8, P, Tstar, TStar, N, Tn, bp, M, b, E6`. -/
abbrev rcl27AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl27AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord1 d M N P ≅ rcl27AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))))

/-- The word after step 3: `E8, P, Tstar, Eb, Ca, N, Tn, bp, M, b, E6`. -/
abbrev rcl27AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl27AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord2 d M N P ≅ rcl27AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, P, Tstar, Eb, Ca, N, Cc, Ed, bp, M, b, E6`. -/
abbrev rcl27AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl27AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord3 d M N P ≅ rcl27AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _)))))))

/-- The word after ladder of right move 27 (`hsRDWord1`). -/
abbrev rcl27BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRDWord1 d M N P

/-- The word after step 1: `E8, P, Tstar, TStar, N, M, bp, b, E6`. -/
abbrev rcl27BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl27BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27BWord0 d M N P ≅ rcl27BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))

/-- The word after step 2: `E8, P, Tstar, TStar, N, Tn, M, bp, b, E6`. -/
abbrev rcl27BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl27BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27BWord1 d M N P ≅ rcl27BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))))

/-- The word after step 3: `E8, P, Tstar, Eb, Ca, N, Tn, M, bp, b, E6`. -/
abbrev rcl27BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl27BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27BWord2 d M N P ≅ rcl27BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, P, Tstar, Eb, Ca, N, Cc, Ed, M, bp, b, E6`. -/
abbrev rcl27BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl27BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27BWord3 d M N P ≅ rcl27BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _)))))))

/-- The run on the word before ladder of right move 27 (4 steps). -/
noncomputable def rcl27A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord0 d M N P ≅ rcl27AWord4 d M N P :=
  rcl27AStep1 d M N P ≪≫
    rcl27AStep2 d M N P ≪≫
    rcl27AStep3 d M N P ≪≫
    rcl27AStep4 d M N P

/-- The run on the word after ladder of right move 27 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl27B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord1 d M N P ≅ rcl27BWord4 d M N P :=
  rcl27BStep1 d M N P ≪≫
    rcl27BStep2 d M N P ≪≫
    rcl27BStep3 d M N P ≪≫
    rcl27BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl27M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ M) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (M ⊗ₘ (𝟙 d.dual))) :=
  Word.transport M (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The move of ladder of right move 27 transported to the word after 1 steps of the run. -/
noncomputable def rcl27M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord1 d M N P ≅ rcl27BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl27M1Aux1 d M N P).symm) _ ≪≫ α_ _ _ _))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl27M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ M) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (M ⊗ₘ (𝟙 d.dual))) :=
  Word.transport M (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The move of ladder of right move 27 transported to the word after 2 steps of the run. -/
noncomputable def rcl27M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord2 d M N P ≅ rcl27BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl27M2Aux1 d M N P).symm) _ ≪≫ α_ _ _ _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl27M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ M) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (M ⊗ₘ (𝟙 d.dual))) :=
  Word.transport M (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The move of ladder of right move 27 transported to the word after 3 steps of the run. -/
noncomputable def rcl27M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord3 d M N P ≅ rcl27BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl27M3Aux1 d M N P).symm) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl27M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual) ⊗ₘ M) ≫ (braid d.dual A)) ≅ ((braid d.dual A) ≫ (M ⊗ₘ (𝟙 d.dual))) :=
  Word.transport M (Word.braid (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))

/-- The move of ladder of right move 27 transported to the word after 4 steps of the run. -/
noncomputable def rcl27M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl27AWord4 d M N P ≅ rcl27BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl27M4Aux1 d M N P).symm) _ ≪≫ α_ _ _ _)))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl27Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDStep1 d M N P).hom ≫ (rcl27BStep1 d M N P).hom = (rcl27AStep1 d M N P).hom ≫ (rcl27M1 d M N P).hom := by
  simp only [hsRDStep1, rcl27BStep1, rcl27AStep1, rcl27M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ (z)))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl27Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl27M1 d M N P).hom ≫ (rcl27BStep2 d M N P).hom = (rcl27AStep2 d M N P).hom ≫ (rcl27M2 d M N P).hom := by
  simp only [rcl27M1, rcl27BStep2, rcl27AStep2, rcl27M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (z)))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl27Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl27M2 d M N P).hom ≫ (rcl27BStep3 d M N P).hom = (rcl27AStep3 d M N P).hom ≫ (rcl27M3 d M N P).hom := by
  simp only [rcl27M2, rcl27BStep3, rcl27AStep3, rcl27M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ (z)))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl27Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl27M3 d M N P).hom ≫ (rcl27BStep4 d M N P).hom = (rcl27AStep4 d M N P).hom ≫ (rcl27M4 d M N P).hom := by
  simp only [rcl27M3, rcl27BStep4, rcl27AStep4, rcl27M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (z))))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of right move 27**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl27M4`). -/
theorem rcl27LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRDStep1 d M N P).hom ≫ (rcl27B d M N P).hom = (rcl27A d M N P).hom ≫ (rcl27M4 d M N P).hom := by
  simp only [rcl27A, rcl27B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl27Sq1 d M N P, reassoc_of% rcl27Sq2 d M N P, reassoc_of% rcl27Sq3 d M N P, rcl27Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
