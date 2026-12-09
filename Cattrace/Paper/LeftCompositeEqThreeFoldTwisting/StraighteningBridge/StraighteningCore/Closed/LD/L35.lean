import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.D
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The insertion ladder of hand move 35 (G4 emitter, `core_ladder.py`)
The square `P_H,35 ≫ ins_36 = ins_35 ≫ P_H⁺,35` of the lift (L): the two pairs inserted on the hand's words before and after the move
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

/-! ### ladder of move 35 (`hsDStep5`, NU): the two runs -/

/-- The word before ladder of move 35 (`hsDWord4`). -/
abbrev lcl35AWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsDWord4 d M N P

/-- The word after step 1: `E8, P, TStar, N, T, M, bp, cs2b, E6`. -/
abbrev lcl35AWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted after `P` (`(tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))`). -/
noncomputable def lcl35AStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord0 d M N P ≅ lcl35AWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))

/-- The word after step 2: `E8, P, TStar, N, Tn, T, M, bp, cs2b, E6`. -/
abbrev lcl35AWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`(tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))`). -/
noncomputable def lcl35AStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord1 d M N P ≅ lcl35AWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))

/-- The word after step 3: `E8, P, Eb, Ca, N, Tn, T, M, bp, cs2b, E6`. -/
abbrev lcl35AWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def lcl35AStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord2 d M N P ≅ lcl35AWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `E8, P, Eb, Ca, N, Cc, Ed, T, M, bp, cs2b, E6`. -/
abbrev lcl35AWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def lcl35AStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord3 d M N P ≅ lcl35AWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _))))))

/-- The word after ladder of move 35 (`hsDWord5`). -/
abbrev lcl35BWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  hsDWord5 d M N P

/-- The word after step 1: `E8, P, TStar, N, T, M, E6`. -/
abbrev lcl35BWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 1: the box `TStar` (`d.TStar`) inserted after `P` (`(tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))`). -/
noncomputable def lcl35BStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35BWord0 d M N P ≅ lcl35BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))

/-- The word after step 2: `E8, P, TStar, N, Tn, T, M, E6`. -/
abbrev lcl35BWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 2: the box `Tn` (`d.T`) inserted after `N` (`(tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))`). -/
noncomputable def lcl35BStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35BWord1 d M N P ≅ lcl35BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))).symm _)))))

/-- The word after step 3: `E8, P, Eb, Ca, N, Tn, T, M, E6`. -/
abbrev lcl35BWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 3: the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`). -/
noncomputable def lcl35BStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35BWord2 d M N P ≅ lcl35BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((α_ _ _ _ ≪≫ α_ _ _ _ : d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)))) _ ≪≫ α_ _ _ _)))

/-- The word after step 4: `E8, P, Eb, Ca, N, Cc, Ed, T, M, E6`. -/
abbrev lcl35BWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A)) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev

/-- Step 4: the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`). -/
noncomputable def lcl35BStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35BWord3 d M N P ≅ lcl35BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual ((whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm : d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) _ ≪≫ α_ _ _ _))))))

/-- The run on the word before ladder of move 35 (4 steps). -/
noncomputable def lcl35A (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord4 d M N P ≅ lcl35AWord4 d M N P :=
  lcl35AStep1 d M N P ≪≫
    lcl35AStep2 d M N P ≪≫
    lcl35AStep3 d M N P ≪≫
    lcl35AStep4 d M N P

/-- The run on the word after ladder of move 35 (4 steps): its first 4 steps, then the old run's steps after the divergence (the same cells on the same words). -/
noncomputable def lcl35B (d : TwoDualizableData A) (M N P : A ⟶ A) : hsDWord5 d M N P ≅ lcl35BWord4 d M N P :=
  lcl35BStep1 d M N P ≪≫
    lcl35BStep2 d M N P ≪≫
    lcl35BStep3 d M N P ≪≫
    lcl35BStep4 d M N P

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M1Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M1Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of move 35 transported to the word after 1 steps of the run. -/
noncomputable def lcl35M1 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord1 d M N P ≅ lcl35BWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lcl35M1Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (lcl35M1Aux2 d M N P)) _ ≪≫ λ_ _)))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M2Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M2Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of move 35 transported to the word after 2 steps of the run. -/
noncomputable def lcl35M2 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord2 d M N P ≅ lcl35BWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lcl35M2Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (lcl35M2Aux2 d M N P)) _ ≪≫ λ_ _))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M3Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M3Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of move 35 transported to the word after 3 steps of the run. -/
noncomputable def lcl35M3 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord3 d M N P ≅ lcl35BWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lcl35M3Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (lcl35M3Aux2 d M N P)) _ ≪≫ λ_ _)))))))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid d.dual A) ≫ (braid A d.dual)) ≅ ((𝟙 (d.dual ⊗ A)) ≫ (((braid d.dual A) ≫ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.braid (Obj.atom d.dual) (Obj.atom A)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of the transported move. -/
noncomputable def lcl35M4Aux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (d.dual ⊗ A)) ≫ ((𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A)))) ≅ (𝟙 (d.dual ⊗ A)) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))

/-- The move of ladder of move 35 transported to the word after 4 steps of the run. -/
noncomputable def lcl35M4 (d : TwoDualizableData A) (M N P : A ⟶ A) : lcl35AWord4 d M N P ≅ lcl35BWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((lcl35M4Aux1 d M N P) ≪≫ whiskerLeftIso (𝟙 (d.dual ⊗ A)) (whiskerRightIso (syllepsis d.dual A) (𝟙 (d.dual ⊗ A))) ≪≫ (lcl35M4Aux2 d M N P)) _ ≪≫ λ_ _))))))))))

/-- Square 1: the transported move past normalizer step 1 (the box `TStar` (`d.TStar`) inserted after `P` (`(tlIso d.dual d.triangleStarIso.symm ≪≫ (tensorFun B).mapId (d.dual, A))`); the interchange law). -/
theorem lcl35Sq1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsDStep5 d M N P).hom ≫ (lcl35BStep1 d M N P).hom = (lcl35AStep1 d M N P).hom ≫ (lcl35M1 d M N P).hom := by
  simp only [hsDStep5, lcl35BStep1, lcl35AStep1, lcl35M1, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ (z))) (dtExch01 _ _).symm

/-- Square 2: the transported move past normalizer step 2 (the box `Tn` (`d.T`) inserted after `N` (`(tlIso d.dual d.triangle.symm ≪≫ (tensorFun B).mapId (d.dual, A))`); the interchange law). -/
theorem lcl35Sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcl35M1 d M N P).hom ≫ (lcl35BStep2 d M N P).hom = (lcl35AStep2 d M N P).hom ≫ (lcl35M2 d M N P).hom := by
  simp only [lcl35M1, lcl35BStep2, lcl35AStep2, lcl35M2, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (z))))) (dtExch01 _ _).symm

/-- Square 3: the transported move past normalizer step 3 (the triangle `TStar` at the top unfolded into `Eb`, `Ca` (`gamma2SlotOpen`); the interchange law). -/
theorem lcl35Sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcl35M2 d M N P).hom ≫ (lcl35BStep3 d M N P).hom = (lcl35AStep3 d M N P).hom ≫ (lcl35M3 d M N P).hom := by
  simp only [lcl35M2, lcl35BStep3, lcl35AStep3, lcl35M3, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ (z))) (dtExch12 _ _).symm

/-- Square 4: the transported move past normalizer step 4 (the triangle `Tn` at the top unfolded into `Cc`, `Ed` (`gamma2SlotOpen`); the interchange law). -/
theorem lcl35Sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lcl35M3 d M N P).hom ≫ (lcl35BStep4 d M N P).hom = (lcl35AStep4 d M N P).hom ≫ (lcl35M4 d M N P).hom := by
  simp only [lcl35M3, lcl35BStep4, lcl35AStep4, lcl35M4, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  exact congrArg (fun z => d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (z)))))) (dtExch12 _ _).symm

/-- **(LD), transport part, for ladder of move 35**: the move followed by the run on the new word is the run on the old word followed by the move at the end (`lcl35M4`). -/
theorem lcl35LDt (d : TwoDualizableData A) (M N P : A ⟶ A) : (hsDStep5 d M N P).hom ≫ (lcl35B d M N P).hom = (lcl35A d M N P).hom ≫ (lcl35M4 d M N P).hom := by
  simp only [lcl35A, lcl35B, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [reassoc_of% lcl35Sq1 d M N P, reassoc_of% lcl35Sq2 d M N P, reassoc_of% lcl35Sq3 d M N P, lcl35Sq4 d M N P]

end

end TwoDualizableData

end Cattrace
