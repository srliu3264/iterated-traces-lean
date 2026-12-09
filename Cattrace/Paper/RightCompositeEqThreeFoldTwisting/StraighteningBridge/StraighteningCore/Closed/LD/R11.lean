import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of right hand move 11 (`hsRAStep11`, NU⁻¹; W2 worker, `rl_ladder.py` on the G4 emitter `core_ladder.py`/`core_emit.compare_runs`)
The square `P_H',11 ≫ ins_12 = ins_11 ≫ P_H'⁺,11` of the right lift (L'): the two pairs `(Eb, Ca)` (before `N`) and `(Cc, Ed)` (after `N`) inserted on the hand's
words before and after the move (`box_insert` with the triangle iso whiskered by the stack, `box_open` with the rest), the move transported through the four
insertion steps, the four interchange squares, and the ladder square `rcl11LDt` (RL_PLAN.md §1–§3).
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

/-! ### ladder of right move 11 (`hsRAStep11`, NU⁻¹): the two runs -/

/-- The word before ladder of right move 11 (`hsRAWord10`). -/
abbrev rcl11AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord10 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, mid, C2, M, b, E6`. -/
abbrev rcl11AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl11AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord0 d M N P ≅ rcl11AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, mid, C2, M, b, E6`. -/
abbrev rcl11AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl11AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord1 d M N P ≅ rcl11AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, mid, C2, M, b, E6`. -/
abbrev rcl11AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl11AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord2 d M N P ≅ rcl11AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, mid, C2, M, b, E6`. -/
abbrev rcl11AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl11AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord3 d M N P ≅ rcl11AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The word after ladder of right move 11 (`hsRAWord11`). -/
abbrev rcl11BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsRAWord11 d M N P

/-- The word after step 1: `Ey, E8, TStar, N, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl11BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted before `N` on its strand. -/
noncomputable def rcl11BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11BWord0 d M N P ≅ rcl11BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))

/-- The word after step 2: `Ey, E8, TStar, N, Tn, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl11BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N`. -/
noncomputable def rcl11BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11BWord1 d M N P ≅ rcl11BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual (tlIso A (tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A))))).symm _)))))

/-- The word after step 3: `Ey, E8, Eb, Ca, N, Tn, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl11BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def rcl11BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11BWord2 d M N P ≅ rcl11BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `Ey, E8, Eb, Ca, N, Cc, Ed, P, sya, syb, mid, C2, M, b, E6`. -/
abbrev rcl11BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (braid (d.dual ⊗ (A ⊗ d.dual)) A)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def rcl11BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11BWord3 d M N P ≅ rcl11BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) _ ≪≫ α_ _ _ _))))))

/-- The run on the word before ladder of right move 11 (4 steps). -/
noncomputable def rcl11A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord10 d M N P ≅ rcl11AWord4 d M N P :=
  rcl11AStep1 d M N P ≪≫
    rcl11AStep2 d M N P ≪≫
    rcl11AStep3 d M N P ≪≫
    rcl11AStep4 d M N P

/-- The run on the word after ladder of right move 11 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def rcl11B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsRAWord11 d M N P ≅ rcl11BWord4 d M N P :=
  rcl11BStep1 d M N P ≪≫
    rcl11BStep2 d M N P ≪≫
    rcl11BStep3 d M N P ≪≫
    rcl11BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (((𝟙 (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((((braid d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- The move of ladder of right move 11 transported to the word after 1 steps of the run. -/
noncomputable def rcl11M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord1 d M N P ≅ rcl11BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((rcl11M1Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) (whiskerRightIso (trIso ((syllepsis d.dual (A ⊗ d.dual)).symm) A) ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≪≫ (rcl11M1Aux2 d M N P)) _ ≪≫ α_ _ _ _))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (((𝟙 (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((((braid d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- The move of ladder of right move 11 transported to the word after 2 steps of the run. -/
noncomputable def rcl11M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord2 d M N P ≅ rcl11BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((rcl11M2Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) (whiskerRightIso (trIso ((syllepsis d.dual (A ⊗ d.dual)).symm) A) ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≪≫ (rcl11M2Aux2 d M N P)) _ ≪≫ α_ _ _ _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (((𝟙 (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((((braid d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- The move of ladder of right move 11 transported to the word after 3 steps of the run. -/
noncomputable def rcl11M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord3 d M N P ≅ rcl11BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((rcl11M3Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) (whiskerRightIso (trIso ((syllepsis d.dual (A ⊗ d.dual)).symm) A) ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≪≫ (rcl11M3Aux2 d M N P)) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≅ (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ (((𝟙 (d.dual ⊗ (A ⊗ d.dual))) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def rcl11M4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((((braid d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual)) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ (((((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 A)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- The move of ladder of right move 11 transported to the word after 4 steps of the run. -/
noncomputable def rcl11M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl11AWord4 d M N P ≅ rcl11BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((rcl11M4Aux1 d M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A)) ≫ (assocInv d.dual (A ⊗ d.dual) A)) (whiskerRightIso (trIso ((syllepsis d.dual (A ⊗ d.dual)).symm) A) ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≪≫ (rcl11M4Aux2 d M N P)) _ ≪≫ α_ _ _ _)))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted before `N` on its strand; the interchange law). -/
theorem rcl11Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAStep11 d M N P).hom ≫ (rcl11BStep1 d M N P).hom = (rcl11AStep1 d M N P).hom ≫ (rcl11M1 d M N P).hom := by
  simp only [hsRAStep11, rcl11BStep1, rcl11AStep1, rcl11M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N`; the interchange law). -/
theorem rcl11Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl11M1 d M N P).hom ≫ (rcl11BStep2 d M N P).hom = (rcl11AStep2 d M N P).hom ≫ (rcl11M2 d M N P).hom := by
  simp only [rcl11M1, rcl11BStep2, rcl11AStep2, rcl11M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl11Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl11M2 d M N P).hom ≫ (rcl11BStep3 d M N P).hom = (rcl11AStep3 d M N P).hom ≫ (rcl11M3 d M N P).hom := by
  simp only [rcl11M2, rcl11BStep3, rcl11AStep3, rcl11M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ (z))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem rcl11Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl11M3 d M N P).hom ≫ (rcl11BStep4 d M N P).hom = (rcl11AStep4 d M N P).hom ≫ (rcl11M4 d M N P).hom := by
  simp only [rcl11M3, rcl11BStep4, rcl11AStep4, rcl11M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ◁ (z)))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of right move 11**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`rcl11M4`). -/
theorem rcl11LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsRAStep11 d M N P).hom ≫ (rcl11B d M N P).hom = (rcl11A d M N P).hom ≫ (rcl11M4 d M N P).hom := by
  simp only [rcl11A, rcl11B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% rcl11Sq1 d M N P, reassoc_of% rcl11Sq2 d M N P, reassoc_of% rcl11Sq3 d M N P, rcl11Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
