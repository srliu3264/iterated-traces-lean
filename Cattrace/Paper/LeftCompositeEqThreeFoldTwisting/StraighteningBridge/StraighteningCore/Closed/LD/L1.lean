import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Support

/-!
# The insertion ladder of hand move 1 (G4 emitter, `core_ladder.py`)
The square `P_H,1 ≫ ins_2 = ins_1 ≫ P_H⁺,1` of the lift (L): the two pairs inserted on the hand's words before and after the move
(`box_insert` with the twist-removal iso whiskered by the stack, `box_open` with the rest), the lifted move, the squares.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### ladder of move 1 (special: swap) -/

/-- The insertion run on the word before ladder of move 1 (special: swap). -/
abbrev lcl1AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsAWord0 d M N P

/-- The word after step 1: `E8, bp, P, TStar, C1, M, E6, N, b, Ex`. -/
abbrev lcl1AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted after `P` (`(trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))`). -/
noncomputable def lcl1AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1AWord0 d M N P ≅ lcl1AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))).symm _))))

/-- The word after step 2: `E8, bp, P, TStar, C1, M, E6, N, Tn, b, Ex`. -/
abbrev lcl1AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`(trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))`). -/
noncomputable def lcl1AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1AWord1 d M N P ≅ lcl1AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))).symm _)))))))))

/-- The word after step 3: `E8, bp, P, Eb, Ca, C1, M, E6, N, Tn, b, Ex`. -/
abbrev lcl1AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` unfolded into `Eb`, `Ca` below the rest. -/
noncomputable def lcl1AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1AWord2 d M N P ≅ lcl1AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (upperTriangleOpen d d.dual) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, bp, P, Eb, Ca, C1, M, E6, N, Cc, Ed, b, Ex`. -/
abbrev lcl1AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def lcl1AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1AWord3 d M N P ≅ lcl1AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (lowerTriangleOpen d d.dual) _ ≪≫ α_ _ _ _))))))))))

/-- The insertion run on the word after ladder of move 1 (special: swap). -/
abbrev lcl1BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsAWord1 d M N P

/-- The word after step 1: `E8, bp, P, TStar, C1, M, N, E6, b, Ex`. -/
abbrev lcl1BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted after `P` (`(trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))`). -/
noncomputable def lcl1BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1BWord0 d M N P ≅ lcl1BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))).symm _))))

/-- The word after step 2: `E8, bp, P, TStar, C1, M, N, Tn, E6, b, Ex`. -/
abbrev lcl1BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`(trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))`). -/
noncomputable def lcl1BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1BWord1 d M N P ≅ lcl1BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))).symm _))))))))

/-- The word after step 3: `E8, bp, P, Eb, Ca, C1, M, N, Tn, E6, b, Ex`. -/
abbrev lcl1BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` unfolded into `Eb`, `Ca` below the rest. -/
noncomputable def lcl1BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1BWord2 d M N P ≅ lcl1BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (upperTriangleOpen d d.dual) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, bp, P, Eb, Ca, C1, M, N, Cc, Ed, E6, b, Ex`. -/
abbrev lcl1BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def lcl1BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1BWord3 d M N P ≅ lcl1BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (lowerTriangleOpen d (d.dual ⊗ (A ⊗ d.dual))) _ ≪≫ α_ _ _ _)))))))))

/-- The lifted move: the hand's move on the lifted word, the riding pair closed, its box moved, the pair reopened. -/
abbrev lcl1PWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  lcl1AWord4 d M N P

/-- The word after step 1: `E8, bp, P, Eb, Ca, C1, M, N, E6, Cc, Ed, b, Ex`. -/
abbrev lcl1PWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: `N` past `E6`. -/
noncomputable def lcl1PStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1PWord0 d M N P ≅ lcl1PWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange N (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 2: `E8, bp, P, Eb, Ca, C1, M, N, E6, Tn, b, Ex`. -/
abbrev lcl1PWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the pair `Cc`, `Ed` closed into the triangle `Tn`. -/
noncomputable def lcl1PStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1PWord1 d M N P ≅ lcl1PWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lowerTriangleOpen d d.dual).symm) _))))))))))

/-- The word after step 3: `E8, bp, P, Eb, Ca, C1, M, N, Tn, E6, b, Ex`. -/
abbrev lcl1PWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: `Tn` past `E6`. -/
noncomputable def lcl1PStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1PWord2 d M N P ≅ lcl1PWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange d.T (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) _ ≪≫ α_ _ _ _)))))))))

/-- The word after step 4: `E8, bp, P, Eb, Ca, C1, M, N, Cc, Ed, E6, b, Ex`. -/
abbrev lcl1PWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def lcl1PStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1PWord3 d M N P ≅ lcl1PWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (lowerTriangleOpen d (d.dual ⊗ (A ⊗ d.dual))) _ ≪≫ α_ _ _ _)))))))))

/-- The insertion run on the old word (4 steps). -/
noncomputable def lcl1A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAWord0 d M N P ≅ lcl1AWord4 d M N P :=
  lcl1AStep1 d M N P ≪≫
    lcl1AStep2 d M N P ≪≫
    lcl1AStep3 d M N P ≪≫
    lcl1AStep4 d M N P

/-- The insertion run on the new word (4 steps). -/
noncomputable def lcl1B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsAWord1 d M N P ≅ lcl1BWord4 d M N P :=
  lcl1BStep1 d M N P ≪≫
    lcl1BStep2 d M N P ≪≫
    lcl1BStep3 d M N P ≪≫
    lcl1BStep4 d M N P

/-- The lifted move `P_H⁺` of ladder of move 1 (special: swap): 4 cells (the end word is the new run's end word, `lcl1BWord4`). -/
noncomputable def lcl1M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl1AWord4 d M N P ≅ lcl1BWord4 d M N P :=
  lcl1PStep1 d M N P ≪≫
    lcl1PStep2 d M N P ≪≫
    lcl1PStep3 d M N P ≪≫
    (lcl1PStep4 d M N P ≪≫ eqToIso (by rfl))

/-- **The core of the swap law for a box on the first factor** (`blockInterchange f g` with the unit box `f ≅ 𝟙 X` inserted
by `trIso φ.symm _ ≪≫ ι`): `blockInterchange_natural_left` at `φ` and the unit case `blockInterchange_id_unit`. -/
theorem ldSwapCore_left {X Y Y' : B} (g : Y ⟶ Y') {f : X ⟶ X} (φ : 𝟙 X ≅ f) :
    (𝟙 X ⊗ₘ g) ◁ (trIso φ.symm Y' ≪≫ (tensorFun B).mapId (X, Y')).inv ≫ (blockInterchange f g).hom =
      (ρ_ (𝟙 X ⊗ₘ g)).hom ≫ (λ_ (𝟙 X ⊗ₘ g)).inv ≫
        (trIso φ.symm Y ≪≫ (tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ g) := by
  have e1 : (trIso φ.symm Y' ≪≫ (tensorFun B).mapId (X, Y')).inv =
      ((tensorFun B).mapId (X, Y')).inv ≫ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y')) := rfl
  have e2 : (trIso φ.symm Y ≪≫ (tensorFun B).mapId (X, Y)).inv =
      ((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 Y)) := rfl
  have hu := blockInterchange_id_unit (X := X) g
  rw [Iso.inv_comp_eq] at hu
  rw [e1, e2, whiskerLeft_comp, Category.assoc, blockInterchange_natural_left, ← Category.assoc, hu,
    comp_whiskerRight]
  simp only [Category.assoc]

/-- **(LD) for ladder of move 1 (special: swap)** (brick: the pair rides with its anchor — the coherence of `box_insert` with the swap, `braidNat_natural` at the triangle iso): the move followed by the insertion run on the new word is the run on the old word followed by the lifted move. -/
theorem lcl1LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsAStep1 d M N P).hom ≫ (lcl1B d M N P).hom = (lcl1A d M N P).hom ≫ (lcl1M4 d M N P).hom := by
  -- body: G2, 2026-10-26, lean/.sandbox/G2/G4handoff/ldbricks/BODIES.md (md5 cc198d54a14f922cb0b4780b4ffa2adb), witness W_LD1.lean 5068adb954c18ab287b1cf98fb2be288
  have key := ldSwapMoveLayer (blockInterchange N (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))
    (trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))
    (trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))
    (blockInterchange d.T (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))
    (lowerTriangleOpen d d.dual) (lowerTriangleOpen d (d.dual ⊗ (A ⊗ d.dual))) ((braid A d.dual) ≫ d.ev)
    (ldSwapCore_left (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) d.triangle)
  unfold hsAStep1 lcl1B lcl1A lcl1M4 lcl1AStep1 lcl1AStep2 lcl1AStep3 lcl1AStep4 lcl1BStep1 lcl1BStep2 lcl1BStep3
    lcl1BStep4 lcl1PStep1 lcl1PStep2 lcl1PStep3 lcl1PStep4
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Category.assoc, ← whiskerLeft_comp]
  apply congrArg; apply congrArg; apply congrArg
  refine ldSwapTStarLayer (trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))
    (upperTriangleOpen d d.dual) _ _ _ _ _ ?_
  simp only [← whiskerLeft_comp]
  apply congrArg; apply congrArg
  simp only [whiskerLeft_comp, Category.assoc] at key ⊢
  exact key

end

end TwoDualizableData

end Cattrace
