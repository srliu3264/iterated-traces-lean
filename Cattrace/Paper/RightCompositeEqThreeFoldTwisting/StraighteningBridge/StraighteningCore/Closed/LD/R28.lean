import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.D
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 28 (`hsRDStep2`, NU; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',28 ≫ ins_29 = ins_28 ≫ P_H'⁺,28` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl28LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 28 (`hsRDStep2`, NU): the two runs -/

/-- The word before ladder of right move 28 (`hsRDWord1`). -/
abbrev rcl28AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRDWord1 d M N P

/-- The word after step 1: `E8, P, Tstar, TStar, N, M, bp, b, E6`. -/
abbrev rcl28AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl28AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord0 d M N P ≅ rcl28AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))

/-- The word after step 2: `E8, P, Tstar, TStar, N, Tn, M, bp, b, E6`. -/
abbrev rcl28AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl28AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord1 d M N P ≅ rcl28AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))))

/-- The word after step 3: `E8, P, Tstar, Eb, Ca, N, Tn, M, bp, b, E6`. -/
abbrev rcl28AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl28AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord2 d M N P ≅ rcl28AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, P, Tstar, Eb, Ca, N, Cc, Ed, M, bp, b, E6`. -/
abbrev rcl28AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl28AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord3 d M N P ≅ rcl28AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _)))))))

/-- The word after ladder of right move 28 (`hsRDWord2`). -/
abbrev rcl28BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRDWord2 d M N P

/-- The word after step 1: `E8, P, Tstar, TStar, N, M, E6`. -/
abbrev rcl28BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl28BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28BWord0 d M N P ≅ rcl28BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))

/-- The word after step 2: `E8, P, Tstar, TStar, N, Tn, M, E6`. -/
abbrev rcl28BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl28BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28BWord1 d M N P ≅ rcl28BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _))))))

/-- The word after step 3: `E8, P, Tstar, Eb, Ca, N, Tn, M, E6`. -/
abbrev rcl28BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl28BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28BWord2 d M N P ≅ rcl28BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, P, Tstar, Eb, Ca, N, Cc, Ed, M, E6`. -/
abbrev rcl28BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl28BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28BWord3 d M N P ≅ rcl28BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _)))))))

/-- The run on the word before ladder of right move 28 (4 steps). -/
noncomputable def rcl28A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord1 d M N P ≅ rcl28AWord4 d M N P :=
  rcl28AStep1 d M N P ≪≫
    rcl28AStep2 d M N P ≪≫
    rcl28AStep3 d M N P ≪≫
    rcl28AStep4 d M N P

/-- The run on the word after ladder of right move 28 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl28B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRDWord2 d M N P ≅ rcl28BWord4 d M N P :=
  rcl28BStep1 d M N P ≪≫
    rcl28BStep2 d M N P ≪≫
    rcl28BStep3 d M N P ≪≫
    rcl28BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of right move 28 transported to the word after 1 steps of the run. -/
noncomputable def rcl28M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord1 d M N P ≅ rcl28BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl28M1Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (rcl28M1Aux2 d M N P)) _ ≪≫ λ_ _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of right move 28 transported to the word after 2 steps of the run. -/
noncomputable def rcl28M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord2 d M N P ≅ rcl28BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl28M2Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (rcl28M2Aux2 d M N P)) _ ≪≫ λ_ _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of right move 28 transported to the word after 3 steps of the run. -/
noncomputable def rcl28M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord3 d M N P ≅ rcl28BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl28M3Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (rcl28M3Aux2 d M N P)) _ ≪≫ λ_ _)))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl28M4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of right move 28 transported to the word after 4 steps of the run. -/
noncomputable def rcl28M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl28AWord4 d M N P ≅ rcl28BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl28M4Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (rcl28M4Aux2 d M N P)) _ ≪≫ λ_ _))))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl28Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRDStep2 d M N P).hom ≫ (rcl28BStep1 d M N P).hom = (rcl28AStep1 d M N P).hom ≫ (rcl28M1 d M N P).hom := by
  simp only [hsRDStep2, rcl28BStep1, rcl28AStep1, rcl28M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ (z)))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl28Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl28M1 d M N P).hom ≫ (rcl28BStep2 d M N P).hom = (rcl28AStep2 d M N P).hom ≫ (rcl28M2 d M N P).hom := by
  simp only [rcl28M1, rcl28BStep2, rcl28AStep2, rcl28M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (z)))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl28Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl28M2 d M N P).hom ≫ (rcl28BStep3 d M N P).hom = (rcl28AStep3 d M N P).hom ≫ (rcl28M3 d M N P).hom := by
  simp only [rcl28M2, rcl28BStep3, rcl28AStep3, rcl28M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ (z)))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl28Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl28M3 d M N P).hom ≫ (rcl28BStep4 d M N P).hom = (rcl28AStep4 d M N P).hom ≫ (rcl28M4 d M N P).hom := by
  simp only [rcl28M3, rcl28BStep4, rcl28AStep4, rcl28M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (z))))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of right move 28**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl28M4`). -/
theorem rcl28LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRDStep2 d M N P).hom ≫ (rcl28B d M N P).hom = (rcl28A d M N P).hom ≫ (rcl28M4 d M N P).hom := by
  simp only [rcl28A, rcl28B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl28Sq1 d M N P, reassoc_of% rcl28Sq2 d M N P, reassoc_of% rcl28Sq3 d M N P, rcl28Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
