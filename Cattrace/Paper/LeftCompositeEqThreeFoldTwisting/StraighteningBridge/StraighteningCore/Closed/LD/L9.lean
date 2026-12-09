import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.B
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Support
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2

/-!
# The insertion ladder of hand move 9 (G4 emitter, `core_ladder.py`)
The square `P_H,9 ≫ ins_10 = ins_9 ≫ P_H⁺,9` of the lift (L): the two pairs inserted on the hand's words before and after the move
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

/-! ### ladder of move 9 (special: across) -/

/-- The insertion run on the word before ladder of move 9 (special: across). -/
abbrev lcl9AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsBWord4 d M N P

/-- The word after step 1: `E8, bp, P, TStar, C1, M, bx, N, c63+b, E6, Ex`. -/
abbrev lcl9AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted after `P` (`(trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))`). -/
noncomputable def lcl9AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9AWord0 d M N P ≅ lcl9AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))).symm _))))

/-- The word after step 2: `E8, bp, P, TStar, C1, M, bx, N, Tn, c63+b, E6, Ex`. -/
abbrev lcl9AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`(trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))`). -/
noncomputable def lcl9AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9AWord1 d M N P ≅ lcl9AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))).symm _)))))))))

/-- The word after step 3: `E8, bp, P, Eb, Ca, C1, M, bx, N, Tn, c63+b, E6, Ex`. -/
abbrev lcl9AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 3: the triangle `TStar` unfolded into `Eb`, `Ca` below the rest. -/
noncomputable def lcl9AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9AWord2 d M N P ≅ lcl9AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (upperTriangleOpen d d.dual) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, bp, P, Eb, Ca, C1, M, bx, N, Cc, Ed, c63+b, E6, Ex`. -/
abbrev lcl9AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def lcl9AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9AWord3 d M N P ≅ lcl9AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (lowerTriangleOpen d (d.dual ⊗ (A ⊗ d.dual))) _ ≪≫ α_ _ _ _))))))))))

/-- The insertion run on the word after ladder of move 9 (special: across). -/
abbrev lcl9BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsBWord5 d M N P

/-- The word after step 1: `E8, bp, P, TStar, C1, M, N, bx, c63+b, E6, Ex`. -/
abbrev lcl9BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted after `P` (`(trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))`). -/
noncomputable def lcl9BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9BWord0 d M N P ≅ lcl9BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((trIso (d.triangleStarIso.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual))).symm _))))

/-- The word after step 2: `E8, bp, P, TStar, C1, M, N, Tn, bx, c63+b, E6, Ex`. -/
abbrev lcl9BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`(tlIso A (tlIso d.dual (trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual)) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ d.dual))) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))`). -/
noncomputable def lcl9BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9BWord1 d M N P ≅ lcl9BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso A (tlIso d.dual (trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual)) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ d.dual))) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))).symm _))))))))

/-- The word after step 3: `E8, bp, P, Eb, Ca, C1, M, N, Tn, bx, c63+b, E6, Ex`. -/
abbrev lcl9BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 3: the triangle `TStar` unfolded into `Eb`, `Ca` below the rest. -/
noncomputable def lcl9BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9BWord2 d M N P ≅ lcl9BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (upperTriangleOpen d d.dual) _ ≪≫ α_ _ _ _))))

/-- The word after step 4: `E8, bp, P, Eb, Ca, C1, M, N, Cc, Ed, bx, c63+b, E6, Ex`. -/
abbrev lcl9BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def lcl9BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9BWord3 d M N P ≅ lcl9BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (lowerTriangleOpen d d.dual))) _ ≪≫ α_ _ _ _)))))))))

/-- The lifted move: the hand's move on the lifted word, the riding pair closed, its box moved, the pair reopened. -/
abbrev lcl9PWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  lcl9AWord4 d M N P

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def lcl9PAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (N ⊗ₘ (𝟙 d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual))))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))))

/-- The word after step 1: `E8, bp, P, Eb, Ca, C1, M, N, bx, Cc, Ed, c63+b, E6, Ex`. -/
abbrev lcl9PWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 1: `N` across `bx` (its strand braided). -/
noncomputable def lcl9PStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9PWord0 d M N P ≅ lcl9PWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (lcl9PAux1 d M N P).symm) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 2: `E8, bp, P, Eb, Ca, C1, M, N, bx, Tn, c63+b, E6, Ex`. -/
abbrev lcl9PWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 2: the pair `Cc`, `Ed` closed into the triangle `Tn`. -/
noncomputable def lcl9PStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9PWord1 d M N P ≅ lcl9PWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lowerTriangleOpen d (d.dual ⊗ (A ⊗ d.dual))).symm) _))))))))))

/-- A bookkeeping cell of step 3 (`Word.transport`). -/
noncomputable def lcl9PAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (d.T ⊗ₘ (𝟙 d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (d.T ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual))))) :=
  Word.transport d.T (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))))

/-- The word after step 3: `E8, bp, P, Eb, Ca, C1, M, N, Tn, bx, c63+b, E6, Ex`. -/
abbrev lcl9PWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 3: `Tn` across `bx` (its strand braided). -/
noncomputable def lcl9PStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9PWord2 d M N P ≅ lcl9PWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (lcl9PAux2 d M N P).symm) _ ≪≫ α_ _ _ _)))))))))

/-- The word after step 4: `E8, bp, P, Eb, Ca, C1, M, N, Cc, Ed, bx, c63+b, E6, Ex`. -/
abbrev lcl9PWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 4: the triangle `Tn` unfolded into `Cc`, `Ed` below the rest. -/
noncomputable def lcl9PStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9PWord3 d M N P ≅ lcl9PWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (lowerTriangleOpen d d.dual))) _ ≪≫ α_ _ _ _)))))))))

/-- The insertion run on the old word (4 steps). -/
noncomputable def lcl9A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord4 d M N P ≅ lcl9AWord4 d M N P :=
  lcl9AStep1 d M N P ≪≫
    lcl9AStep2 d M N P ≪≫
    lcl9AStep3 d M N P ≪≫
    lcl9AStep4 d M N P

/-- The insertion run on the new word (4 steps). -/
noncomputable def lcl9B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord5 d M N P ≅ lcl9BWord4 d M N P :=
  lcl9BStep1 d M N P ≪≫
    lcl9BStep2 d M N P ≪≫
    lcl9BStep3 d M N P ≪≫
    lcl9BStep4 d M N P

/-- The lifted move `P_H⁺` of ladder of move 9 (special: across): 4 cells (the end word is the new run's end word, `lcl9BWord4`). -/
noncomputable def lcl9M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl9AWord4 d M N P ≅ lcl9BWord4 d M N P :=
  lcl9PStep1 d M N P ≪≫
    lcl9PStep2 d M N P ≪≫
    lcl9PStep3 d M N P ≪≫
    (lcl9PStep4 d M N P ≪≫ eqToIso (by rfl))

/-- **The core of the slide law across a coherence word** (`(Word.transport f w).symm` with the unit box `f ≅ 𝟙 X` on the hole,
inserted strand-wise before and after the word): `Word.transport_natural` at `φ` (inverse form) and the unit case
`Word.transport_id` (a unit swap, `unitSwapIso_inv`). -/
theorem ldTransportCore {X : B} {f : X ⟶ X} (φ : 𝟙 X ≅ f) {s t : Obj (Option B)} (w : Word s t) :
    (w.fill X).eval ◁ ((Obj.homIdIso X t).inv ≫ Obj.homMap φ.hom t) ≫ (Word.transport f w).inv =
      (ρ_ (w.fill X).eval).hom ≫ (λ_ (w.fill X).eval).inv ≫
        ((Obj.homIdIso X s).inv ≫ Obj.homMap φ.hom s) ▷ (w.fill X).eval := by
  have hinv : (w.fill X).eval ◁ Obj.homMap φ.hom t ≫ (Word.transport f w).inv =
      (Word.transport (𝟙 X) w).inv ≫ Obj.homMap φ.hom s ▷ (w.fill X).eval := by
    rw [Iso.comp_inv_eq, Category.assoc, Word.transport_natural, Iso.inv_hom_id_assoc]
  rw [whiskerLeft_comp, Category.assoc, hinv, Word.transport_id, unitSwapIso_inv, comp_whiskerRight]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc]

/-- The hole template of the merged crossing `bx` of move 9 (the hole on the third strand before, the first after). -/
abbrev ld9W (d : TwoDualizableData A) : Word (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))) :=
  Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))))

/-- The generated dictionary after the crossing: `trIso triangle.symm ≪≫ ι` then `U_T ⊗ κ` is the strand-wise removal
backwards followed by the box's 2-cell on the hole. -/
theorem ld9_dictT (d : TwoDualizableData A) :
    (trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).hom =
      (Obj.homIdIso A (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))))).inv ≫
        Obj.homMap d.triangle.hom (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))) := by
  show (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual))))) ≫
      (tensorFun B).map₂ (𝟙 d.T ×ₘ (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).mapId (A, d.dual)).inv))) =
    (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual))))))) ≫
      (tensorFun B).map₂ (d.triangle.hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual))))
  have h1 : (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 ((tensorFun B).map (𝟙 (A, d.dual))) :=
    (tensorFun B).map₂_id (𝟙 (A, d.dual))
  have h2 : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 ((tensorFun B).map (𝟙 (A, d.dual)))) =
      𝟙 ((tensorFun B).map ((𝟙 d.dual, (tensorFun B).map (𝟙 (A, d.dual))) : (d.dual, A ⊗ d.dual) ⟶ (d.dual, A ⊗ d.dual))) :=
    (tensorFun B).map₂_id _
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · show d.triangle.hom ≫ 𝟙 d.T = 𝟙 (𝟙 A) ≫ d.triangle.hom
    simp
  · show 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).mapId (A, d.dual)).inv)) =
      (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual))))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual)))
    rw [h1, h2]
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm

/-- The generated dictionary before the crossing (nested `tlIso`s) is the strand-wise removal backwards followed by the
box's 2-cell on the hole. -/
theorem ld9_dictS (d : TwoDualizableData A) :
    (tlIso A (tlIso d.dual (trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual)) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ d.dual))) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv =
      (Obj.homIdIso A (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))))).inv ≫
        Obj.homMap d.triangle.hom (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))) := by
  show ((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)))))) =
    (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual))))))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))))
  have h1 : (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 ((tensorFun B).map (𝟙 (A, d.dual))) :=
    (tensorFun B).map₂_id (𝟙 (A, d.dual))
  have h2 : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 ((tensorFun B).map (𝟙 (A, d.dual)))) =
      𝟙 ((tensorFun B).map ((𝟙 d.dual, (tensorFun B).map (𝟙 (A, d.dual))) : (d.dual, A ⊗ d.dual) ⟶ (d.dual, A ⊗ d.dual))) :=
    (tensorFun B).map₂_id _
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · show 𝟙 (𝟙 A) = 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A)
    simp
  · show ((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)))) =
      (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 d.dual))))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)))
    rw [h1, Category.comp_id, Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · show 𝟙 (𝟙 d.dual) = 𝟙 (𝟙 d.dual) ≫ 𝟙 (𝟙 d.dual)
      simp
    · rfl

/-- **The core of move 9's slide law**: `Tn` across `bx` as the generated step reads it. -/
theorem ld9_core (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ◁ (trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ≫
        (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).hom ≫
          (lcl9PAux2 d M N P).inv) =
      (ρ_ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))).hom ≫ (λ_ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))).inv ≫
        (tlIso A (tlIso d.dual (trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual)) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ d.dual))) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual)))).inv ▷ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) := by
  rw [← whiskerLeft_comp_assoc, ld9_dictT, ld9_dictS]
  exact ldTransportCore d.triangle (ld9W d)

/-- **(LD) for ladder of move 9 (special: across)** (brick: the pair rides with its anchor — the coherence of `box_insert` with the crossing, `braidNat_natural` at the triangle iso): the move followed by the insertion run on the new word is the run on the old word followed by the lifted move. -/
theorem lcl9LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsBStep5 d M N P).hom ≫ (lcl9B d M N P).hom = (lcl9A d M N P).hom ≫ (lcl9M4 d M N P).hom := by
  -- body: G2, 2026-10-26, lean/.sandbox/G2/G4handoff/ldbricks/BODIES.md (md5 59db47855bcae861b3b31cc7cce980fe; batches 2-3, batch 1 unchanged on top), witness W_LD9.lean a148a4c3afa217f9acfdfc852b64efc0
  have key := ldSwapMoveLayer
    (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (hsBAux3 d M N P).symm)
    (trIso (d.triangle.symm) (d.dual ⊗ (A ⊗ d.dual)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))
    (tlIso A (tlIso d.dual (trIso (d.triangle.symm) d.dual ≪≫ (tensorFun B).mapId (A, d.dual)) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ d.dual))) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ d.dual))))
    (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.T) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (lcl9PAux2 d M N P).symm)
    (lowerTriangleOpen d (d.dual ⊗ (A ⊗ d.dual))) (tlComp₁₂ A (tlComp₁₂ d.dual (lowerTriangleOpen d d.dual)))
    ((((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev)
    (ld9_core d M N P)
  unfold hsBStep5 lcl9B lcl9A lcl9M4 lcl9AStep1 lcl9AStep2 lcl9AStep3 lcl9AStep4 lcl9BStep1 lcl9BStep2 lcl9BStep3 lcl9BStep4 lcl9PStep1 lcl9PStep2 lcl9PStep3 lcl9PStep4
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
