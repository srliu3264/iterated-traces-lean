import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 10 (`hsRAStep10`, NU; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',10 ≫ ins_11 = ins_10 ≫ P_H'⁺,10` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl10LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 10 (`hsRAStep10`, NU): the two runs -/

/-- The word before ladder of right move 10 (`hsRAWord9`). -/
abbrev rcl10AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord9 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, bsa, cycb, mid, C2, M, b, E6`. -/
abbrev rcl10AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl10AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord0 d M N P ≅ rcl10AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, bsa, cycb, mid, C2, M, b, E6`. -/
abbrev rcl10AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl10AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord1 d M N P ≅ rcl10AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, bsa, cycb, mid, C2, M, b, E6`. -/
abbrev rcl10AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl10AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord2 d M N P ≅ rcl10AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, bsa, cycb, mid, C2, M, b, E6`. -/
abbrev rcl10AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl10AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord3 d M N P ≅ rcl10AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The word after ladder of right move 10 (`hsRAWord10`). -/
abbrev rcl10BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord10 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, mid, C2, M, b, E6`. -/
abbrev rcl10BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl10BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10BWord0 d M N P ≅ rcl10BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, mid, C2, M, b, E6`. -/
abbrev rcl10BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl10BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10BWord1 d M N P ≅ rcl10BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, mid, C2, M, b, E6`. -/
abbrev rcl10BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl10BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10BWord2 d M N P ≅ rcl10BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, mid, C2, M, b, E6`. -/
abbrev rcl10BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl10BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10BWord3 d M N P ≅ rcl10BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The run on the word before ladder of right move 10 (4 steps). -/
noncomputable def rcl10A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord9 d M N P ≅ rcl10AWord4 d M N P :=
  rcl10AStep1 d M N P ≪≫
    rcl10AStep2 d M N P ≪≫
    rcl10AStep3 d M N P ≪≫
    rcl10AStep4 d M N P

/-- The run on the word after ladder of right move 10 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl10B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord10 d M N P ≅ rcl10BWord4 d M N P :=
  rcl10BStep1 d M N P ≪≫
    rcl10BStep2 d M N P ≪≫
    rcl10BStep3 d M N P ≪≫
    rcl10BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((((braid (d.dual ⊗ A) d.dual) ≫ (braid d.dual (d.dual ⊗ A))) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ (((𝟙 ((d.dual ⊗ A) ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- The move of ladder of right move 10 transported to the word after 1 steps of the run. -/
noncomputable def rcl10M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord1 d M N P ≅ rcl10BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl10M1Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) (whiskerRightIso (trIso (syllepsis (d.dual ⊗ A) d.dual) A) ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ (rcl10M1Aux2 d M N P)) _ ≪≫ λ_ _))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((((braid (d.dual ⊗ A) d.dual) ≫ (braid d.dual (d.dual ⊗ A))) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ (((𝟙 ((d.dual ⊗ A) ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- The move of ladder of right move 10 transported to the word after 2 steps of the run. -/
noncomputable def rcl10M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord2 d M N P ≅ rcl10BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl10M2Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) (whiskerRightIso (trIso (syllepsis (d.dual ⊗ A) d.dual) A) ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ (rcl10M2Aux2 d M N P)) _ ≪≫ λ_ _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((((braid (d.dual ⊗ A) d.dual) ≫ (braid d.dual (d.dual ⊗ A))) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ (((𝟙 ((d.dual ⊗ A) ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- The move of ladder of right move 10 transported to the word after 3 steps of the run. -/
noncomputable def rcl10M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord3 d M N P ≅ rcl10BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl10M3Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) (whiskerRightIso (trIso (syllepsis (d.dual ⊗ A) d.dual) A) ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ (rcl10M3Aux2 d M N P)) _ ≪≫ λ_ _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((((braid (d.dual ⊗ A) d.dual) ≫ (braid d.dual (d.dual ⊗ A))) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl10M4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ (((𝟙 ((d.dual ⊗ A) ⊗ d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- The move of ladder of right move 10 transported to the word after 4 steps of the run. -/
noncomputable def rcl10M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl10AWord4 d M N P ≅ rcl10BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl10M4Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) (whiskerRightIso (trIso (syllepsis (d.dual ⊗ A) d.dual) A) ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ (rcl10M4Aux2 d M N P)) _ ≪≫ λ_ _)))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl10Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAStep10 d M N P).hom ≫ (rcl10BStep1 d M N P).hom = (rcl10AStep1 d M N P).hom ≫ (rcl10M1 d M N P).hom := by
  simp only [hsRAStep10, rcl10BStep1, rcl10AStep1, rcl10M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl10Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl10M1 d M N P).hom ≫ (rcl10BStep2 d M N P).hom = (rcl10AStep2 d M N P).hom ≫ (rcl10M2 d M N P).hom := by
  simp only [rcl10M1, rcl10BStep2, rcl10AStep2, rcl10M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl10Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl10M2 d M N P).hom ≫ (rcl10BStep3 d M N P).hom = (rcl10AStep3 d M N P).hom ≫ (rcl10M3 d M N P).hom := by
  simp only [rcl10M2, rcl10BStep3, rcl10AStep3, rcl10M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl10Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl10M3 d M N P).hom ≫ (rcl10BStep4 d M N P).hom = (rcl10AStep4 d M N P).hom ≫ (rcl10M4 d M N P).hom := by
  simp only [rcl10M3, rcl10BStep4, rcl10AStep4, rcl10M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z)))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of right move 10**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl10M4`). -/
theorem rcl10LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRAStep10 d M N P).hom ≫ (rcl10B d M N P).hom = (rcl10A d M N P).hom ≫ (rcl10M4 d M N P).hom := by
  simp only [rcl10A, rcl10B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl10Sq1 d M N P, reassoc_of% rcl10Sq2 d M N P, reassoc_of% rcl10Sq3 d M N P, rcl10Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
