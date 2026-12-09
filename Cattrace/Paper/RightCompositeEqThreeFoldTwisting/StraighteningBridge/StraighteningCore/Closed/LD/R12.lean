import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 12 (`hsRAStep12`, NBl; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',12 ≫ ins_13 = ins_12 ≫ P_H'⁺,12` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl12LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 12 (`hsRAStep12`, NBl): the two runs -/

/-- The word before ladder of right move 12 (`hsRAWord11`). -/
abbrev rcl12AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord11 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl12AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl12AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord0 d M N P ≅ rcl12AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl12AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl12AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord1 d M N P ≅ rcl12AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl12AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl12AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord2 d M N P ≅ rcl12AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl12AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl12AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord3 d M N P ≅ rcl12AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The word after ladder of right move 12 (`hsRAWord12`). -/
abbrev rcl12BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord12 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, sya, mid, syb, C2, M, b, E6`. -/
abbrev rcl12BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl12BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12BWord0 d M N P ≅ rcl12BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, sya, mid, syb, C2, M, b, E6`. -/
abbrev rcl12BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl12BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12BWord1 d M N P ≅ rcl12BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, sya, mid, syb, C2, M, b, E6`. -/
abbrev rcl12BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl12BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12BWord2 d M N P ≅ rcl12BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, sya, mid, syb, C2, M, b, E6`. -/
abbrev rcl12BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl12BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12BWord3 d M N P ≅ rcl12BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The run on the word before ladder of right move 12 (4 steps). -/
noncomputable def rcl12A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord11 d M N P ≅ rcl12AWord4 d M N P :=
  rcl12AStep1 d M N P ≪≫
    rcl12AStep2 d M N P ≪≫
    rcl12AStep3 d M N P ≪≫
    rcl12AStep4 d M N P

/-- The run on the word after ladder of right move 12 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl12B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord12 d M N P ≅ rcl12BWord4 d M N P :=
  rcl12BStep1 d M N P ≪≫
    rcl12BStep2 d M N P ≪≫
    rcl12BStep3 d M N P ≪≫
    rcl12BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A))) ≅ (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ (((braid ((A ⊗ d.dual) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≅ ((((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- The move of ladder of right move 12 transported to the word after 1 steps of the run. -/
noncomputable def rcl12M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord1 d M N P ≅ rcl12BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl12M1Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) (whiskerRightIso (braidNat (braid (A ⊗ d.dual) d.dual) (𝟙 A)) (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪≫ (rcl12M1Aux2 d M N P)) _ ≪≫ α_ _ _ _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A))) ≅ (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ (((braid ((A ⊗ d.dual) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≅ ((((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- The move of ladder of right move 12 transported to the word after 2 steps of the run. -/
noncomputable def rcl12M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord2 d M N P ≅ rcl12BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl12M2Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) (whiskerRightIso (braidNat (braid (A ⊗ d.dual) d.dual) (𝟙 A)) (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪≫ (rcl12M2Aux2 d M N P)) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A))) ≅ (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ (((braid ((A ⊗ d.dual) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≅ ((((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- The move of ladder of right move 12 transported to the word after 3 steps of the run. -/
noncomputable def rcl12M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord3 d M N P ≅ rcl12BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl12M3Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) (whiskerRightIso (braidNat (braid (A ⊗ d.dual) d.dual) (𝟙 A)) (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪≫ (rcl12M3Aux2 d M N P)) _ ≪≫ α_ _ _ _)))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A))) ≅ (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl12M4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ (((braid ((A ⊗ d.dual) ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≅ ((((𝟙 A ⊗ₘ (assocInv d.dual d.dual A)) ≫ (assocInv A (d.dual ⊗ d.dual) A)) ≫ (braid (A ⊗ (d.dual ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual))) (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))))

/-- The move of ladder of right move 12 transported to the word after 4 steps of the run. -/
noncomputable def rcl12M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl12AWord4 d M N P ≅ rcl12BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((rcl12M4Aux1 d M N P) ≪≫ whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) (whiskerRightIso (braidNat (braid (A ⊗ d.dual) d.dual) (𝟙 A)) (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪≫ (rcl12M4Aux2 d M N P)) _ ≪≫ α_ _ _ _))))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl12Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAStep12 d M N P).hom ≫ (rcl12BStep1 d M N P).hom = (rcl12AStep1 d M N P).hom ≫ (rcl12M1 d M N P).hom := by
  simp only [hsRAStep12, rcl12BStep1, rcl12AStep1, rcl12M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl12Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl12M1 d M N P).hom ≫ (rcl12BStep2 d M N P).hom = (rcl12AStep2 d M N P).hom ≫ (rcl12M2 d M N P).hom := by
  simp only [rcl12M1, rcl12BStep2, rcl12AStep2, rcl12M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl12Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl12M2 d M N P).hom ≫ (rcl12BStep3 d M N P).hom = (rcl12AStep3 d M N P).hom ≫ (rcl12M3 d M N P).hom := by
  simp only [rcl12M2, rcl12BStep3, rcl12AStep3, rcl12M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl12Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl12M3 d M N P).hom ≫ (rcl12BStep4 d M N P).hom = (rcl12AStep4 d M N P).hom ≫ (rcl12M4 d M N P).hom := by
  simp only [rcl12M3, rcl12BStep4, rcl12AStep4, rcl12M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z)))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of right move 12**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl12M4`). -/
theorem rcl12LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRAStep12 d M N P).hom ≫ (rcl12B d M N P).hom = (rcl12A d M N P).hom ≫ (rcl12M4 d M N P).hom := by
  simp only [rcl12A, rcl12B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl12Sq1 d M N P, reassoc_of% rcl12Sq2 d M N P, reassoc_of% rcl12Sq3 d M N P, rcl12Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
