import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 8 (`hsRAStep8`, HSm; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',8 ≫ ins_9 = ins_8 ≫ P_H'⁺,8` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl8LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 8 (`hsRAStep8`, HSm): the two runs -/

/-- The word before ladder of right move 8 (`hsRAWord7`). -/
abbrev rcl8AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord7 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, bsa, bsb, cyca, cycb, C2, M, b, E6`. -/
abbrev rcl8AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl8AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord0 d M N P ≅ rcl8AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, bsa, bsb, cyca, cycb, C2, M, b, E6`. -/
abbrev rcl8AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl8AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord1 d M N P ≅ rcl8AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, bsa, bsb, cyca, cycb, C2, M, b, E6`. -/
abbrev rcl8AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl8AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord2 d M N P ≅ rcl8AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, bsa, bsb, cyca, cycb, C2, M, b, E6`. -/
abbrev rcl8AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl8AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord3 d M N P ≅ rcl8AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The word after ladder of right move 8 (`hsRAWord8`). -/
abbrev rcl8BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord8 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, bsa, mid, cycb, C2, M, b, E6`. -/
abbrev rcl8BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl8BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8BWord0 d M N P ≅ rcl8BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, bsa, mid, cycb, C2, M, b, E6`. -/
abbrev rcl8BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl8BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8BWord1 d M N P ≅ rcl8BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, bsa, mid, cycb, C2, M, b, E6`. -/
abbrev rcl8BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl8BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8BWord2 d M N P ≅ rcl8BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, bsa, mid, cycb, C2, M, b, E6`. -/
abbrev rcl8BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl8BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8BWord3 d M N P ≅ rcl8BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The run on the word before ladder of right move 8 (4 steps). -/
noncomputable def rcl8A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord7 d M N P ≅ rcl8AWord4 d M N P :=
  rcl8AStep1 d M N P ≪≫
    rcl8AStep2 d M N P ≪≫
    rcl8AStep3 d M N P ≪≫
    rcl8AStep4 d M N P

/-- The run on the word after ladder of right move 8 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl8B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord8 d M N P ≅ rcl8BWord4 d M N P :=
  rcl8BStep1 d M N P ≪≫
    rcl8BStep2 d M N P ≪≫
    rcl8BStep3 d M N P ≪≫
    rcl8BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)))

/-- The move of ladder of right move 8 transported to the word after 1 steps of the run. -/
noncomputable def rcl8M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord1 d M N P ≅ rcl8BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl8M1Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) (whiskerRightIso ((hexSVar₁ d.dual (d.dual ⊗ A) A).symm) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫ (rcl8M1Aux2 d M N P)) _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)))

/-- The move of ladder of right move 8 transported to the word after 2 steps of the run. -/
noncomputable def rcl8M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord2 d M N P ≅ rcl8BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl8M2Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) (whiskerRightIso ((hexSVar₁ d.dual (d.dual ⊗ A) A).symm) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫ (rcl8M2Aux2 d M N P)) _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)))

/-- The move of ladder of right move 8 transported to the word after 3 steps of the run. -/
noncomputable def rcl8M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord3 d M N P ≅ rcl8BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl8M3Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) (whiskerRightIso ((hexSVar₁ d.dual (d.dual ⊗ A) A).symm) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫ (rcl8M3Aux2 d M N P)) _)))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl8M4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid (d.dual ⊗ (d.dual ⊗ A)) A) ≫ (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ (braid (d.dual ⊗ (d.dual ⊗ A)) A)) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)))

/-- The move of ladder of right move 8 transported to the word after 4 steps of the run. -/
noncomputable def rcl8M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl8AWord4 d M N P ≅ rcl8BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl8M4Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) (whiskerRightIso ((hexSVar₁ d.dual (d.dual ⊗ A) A).symm) (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≪≫ (rcl8M4Aux2 d M N P)) _))))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl8Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAStep8 d M N P).hom ≫ (rcl8BStep1 d M N P).hom = (rcl8AStep1 d M N P).hom ≫ (rcl8M1 d M N P).hom := by
  simp only [hsRAStep8, rcl8BStep1, rcl8AStep1, rcl8M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl8Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl8M1 d M N P).hom ≫ (rcl8BStep2 d M N P).hom = (rcl8AStep2 d M N P).hom ≫ (rcl8M2 d M N P).hom := by
  simp only [rcl8M1, rcl8BStep2, rcl8AStep2, rcl8M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl8Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl8M2 d M N P).hom ≫ (rcl8BStep3 d M N P).hom = (rcl8AStep3 d M N P).hom ≫ (rcl8M3 d M N P).hom := by
  simp only [rcl8M2, rcl8BStep3, rcl8AStep3, rcl8M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl8Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl8M3 d M N P).hom ≫ (rcl8BStep4 d M N P).hom = (rcl8AStep4 d M N P).hom ≫ (rcl8M4 d M N P).hom := by
  simp only [rcl8M3, rcl8BStep4, rcl8AStep4, rcl8M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z)))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of right move 8**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl8M4`). -/
theorem rcl8LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRAStep8 d M N P).hom ≫ (rcl8B d M N P).hom = (rcl8A d M N P).hom ≫ (rcl8M4 d M N P).hom := by
  simp only [rcl8A, rcl8B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl8Sq1 d M N P, reassoc_of% rcl8Sq2 d M N P, reassoc_of% rcl8Sq3 d M N P, rcl8Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
