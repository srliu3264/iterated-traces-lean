import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 2 (`hsRAStep2`, jump_under; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',2 ≫ ins_3 = ins_2 ≫ P_H'⁺,2` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl2LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 2 (`hsRAStep2`, jump_under): the two runs -/

/-- The word before ladder of right move 2 (`hsRAWord1`). -/
abbrev rcl2AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord1 d M N P

/-- The word after step 1: `Ey, E8, cross_E8_u12, TStar, N, P, cyc, C2, M, b, E6`. -/
abbrev rcl2AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A) ≫ assoc d.dual A A)) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl2AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord0 d M N P ≅ rcl2AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (trIso (d.triangleStarIso.symm) (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _))))

/-- The word after step 2: `Ey, E8, cross_E8_u12, TStar, N, Tn, P, cyc, C2, M, b, E6`. -/
abbrev rcl2AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A) ≫ assoc d.dual A A)) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl2AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord1 d M N P ≅ rcl2AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (trIso (d.triangle.symm) (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _))))))

/-- The word after step 3: `Ey, E8, cross_E8_u12, Eb, Ca, N, Tn, P, cyc, C2, M, b, E6`. -/
abbrev rcl2AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A) ≫ assoc d.dual A A)) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` unfolded into `Eb`, `Ca` below the rest. -/
noncomputable def rcl2AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord2 d M N P ≅ rcl2AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `Ey, E8, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, cyc, C2, M, b, E6`. -/
abbrev rcl2AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.evDual ⊗ₘ 𝟙 A) ≫ assoc d.dual A A)) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def rcl2AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord3 d M N P ≅ rcl2AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (lowerTriangleOpen d (d.dual ⊗ A))) _ ≪≫ α_ _ _ _)))))))

/-- The word after ladder of right move 2 (`hsRAWord2`). -/
abbrev rcl2BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord2 d M N P

/-- The word after step 1: `Ey, E8, cross_E8_u11, cross_E8_u12, TStar, N, P, cyc, C2, M, b, E6`. -/
abbrev rcl2BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl2BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2BWord0 d M N P ≅ rcl2BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (trIso (d.triangleStarIso.symm) (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 2: `Ey, E8, cross_E8_u11, cross_E8_u12, TStar, N, Tn, P, cyc, C2, M, b, E6`. -/
abbrev rcl2BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl2BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2BWord1 d M N P ≅ rcl2BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (trIso (d.triangle.symm) (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))))

/-- The word after step 3: `Ey, E8, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Tn, P, cyc, C2, M, b, E6`. -/
abbrev rcl2BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` unfolded into `Eb`, `Ca` below the rest. -/
noncomputable def rcl2BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2BWord2 d M N P ≅ rcl2BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (upperTriangleOpen d (d.dual ⊗ A))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 4: `Ey, E8, cross_E8_u11, cross_E8_u12, Eb, Ca, N, Cc, Ed, P, cyc, C2, M, b, E6`. -/
abbrev rcl2BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def rcl2BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2BWord3 d M N P ≅ rcl2BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (lowerTriangleOpen d (d.dual ⊗ A))) _ ≪≫ α_ _ _ _))))))))

/-- The run on the word before ladder of right move 2 (4 steps). -/
noncomputable def rcl2A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord1 d M N P ≅ rcl2AWord4 d M N P :=
  rcl2AStep1 d M N P ≪≫
    rcl2AStep2 d M N P ≪≫
    rcl2AStep3 d M N P ≪≫
    rcl2AStep4 d M N P

/-- The run on the word after ladder of right move 2 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl2B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord2 d M N P ≅ rcl2BWord4 d M N P :=
  rcl2BStep1 d M N P ≪≫
    rcl2BStep2 d M N P ≪≫
    rcl2BStep3 d M N P ≪≫
    rcl2BStep4 d M N P

/-- The move of ladder of right move 2 transported to the word after 1 steps of the run. -/
noncomputable def rcl2M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord1 d M N P ≅ rcl2BWord1 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso (jumpUnderStrand d.dual A d.evDual) _ ≪≫ α_ _ _ _))

/-- The move of ladder of right move 2 transported to the word after 2 steps of the run. -/
noncomputable def rcl2M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord2 d M N P ≅ rcl2BWord2 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso (jumpUnderStrand d.dual A d.evDual) _ ≪≫ α_ _ _ _))

/-- The move of ladder of right move 2 transported to the word after 3 steps of the run. -/
noncomputable def rcl2M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord3 d M N P ≅ rcl2BWord3 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso (jumpUnderStrand d.dual A d.evDual) _ ≪≫ α_ _ _ _))

/-- The move of ladder of right move 2 transported to the word after 4 steps of the run. -/
noncomputable def rcl2M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl2AWord4 d M N P ≅ rcl2BWord4 d M N P :=
  whiskerLeftIso _ ((whiskerRightIso (jumpUnderStrand d.dual A d.evDual) _ ≪≫ α_ _ _ _))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl2Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAStep2 d M N P).hom ≫ (rcl2BStep1 d M N P).hom = (rcl2AStep1 d M N P).hom ≫ (rcl2M1 d M N P).hom := by
  simp only [hsRAStep2, rcl2BStep1, rcl2AStep1, rcl2M1, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch12 _ _)

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl2Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl2M1 d M N P).hom ≫ (rcl2BStep2 d M N P).hom = (rcl2AStep2 d M N P).hom ≫ (rcl2M2 d M N P).hom := by
  simp only [rcl2M1, rcl2BStep2, rcl2AStep2, rcl2M2, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch12 _ _)

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` unfolded into `Eb`, `Ca` below the rest; the interchange law). -/
theorem rcl2Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl2M2 d M N P).hom ≫ (rcl2BStep3 d M N P).hom = (rcl2AStep3 d M N P).hom ≫ (rcl2M3 d M N P).hom := by
  simp only [rcl2M2, rcl2BStep3, rcl2AStep3, rcl2M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch12 _ _)

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` unfolded into `Cc`, `Ed` below the rest; the interchange law). -/
theorem rcl2Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl2M3 d M N P).hom ≫ (rcl2BStep4 d M N P).hom = (rcl2AStep4 d M N P).hom ≫ (rcl2M4 d M N P).hom := by
  simp only [rcl2M3, rcl2BStep4, rcl2AStep4, rcl2M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ (z)) (dtExch12 _ _)

/-- **(LD), transport part, for ladder of right move 2**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl2M4`). -/
theorem rcl2LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRAStep2 d M N P).hom ≫ (rcl2B d M N P).hom = (rcl2A d M N P).hom ≫ (rcl2M4 d M N P).hom := by
  simp only [rcl2A, rcl2B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl2Sq1 d M N P, reassoc_of% rcl2Sq2 d M N P, reassoc_of% rcl2Sq3 d M N P, rcl2Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
