import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.A

/-!
# Part H (`lem_left_composite_straightening_core`): the hand program's phase B as engine moves

Scratch of the G4 worker (hand_stage.py). Phase B (`sigmaLower`: rows B1a, B1b, B2, B3.1-18, B4 of G1's str0_cells.md) read on the
slot-free event word after phase A: B1 (the source `C1` from above the pair `(7 6)` to below it, `⟦(3 4) ▷ (7 6)⟧` created) as two
`jump_under` and a hexagon merge `'r'`; B2 (the boxes `M`, `N` before the crossing) as two `box_across_cross`; B3 (the braid-word
rewrite `cyclicShiftBraid`) as ten rule cells on the crossing events (hexagon splits/merges with bundles, Yang–Baxter `braidNat (𝟙 X)
(braid Y Z)`, syllepsis cancellation/insertion), the other eight rows being bookkeeping; B4 (the sinks before `⟦(6 3) ▷ (4 7)⟧`) as a
hexagon split and the two slides of `E6` backwards.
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

/-- The event word after phase A (`hsAWord4`): the word before the first step of phase B. -/
abbrev hsBWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- The word after step 1: `E8, bp, P, C1, cross_C1_u6, M, N, c63+b, E6, Ex`. -/
abbrev hsBWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 1: `C1` jumps under `e8A*`. -/
noncomputable def hsBStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord0 d M N P ≅ hsBWord1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (jumpUnderTop d.dual d.coev)) _ ≪≫ α_ _ _ _))))

/-- The word after step 2: `E8, bp, P, C1, cross_C1_u7, cross_C1_u6, M, N, c63+b, E6, Ex`. -/
abbrev hsBWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 2: `C1` jumps under `pA`. -/
noncomputable def hsBStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord1 d M N P ≅ hsBWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (jumpUnderStrand A d.dual d.coev) _ ≪≫ α_ _ _ _))))

/-- A bookkeeping cell of step 3 (`rebr`). -/
noncomputable def hsBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ (𝟙 A ⊗ₘ (assoc A d.dual d.dual)))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) ≅ ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assocInv (A ⊗ d.dual) A d.dual) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 d.dual) ≫ ((assoc A (A ⊗ d.dual) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual)))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- The word after step 3: `E8, bp, P, C1, bx, M, N, c63+b, E6, Ex`. -/
abbrev hsBWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 3: hexagon merge of `cross_C1_u7`, `cross_C1_u6`. -/
noncomputable def hsBStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord2 d M N P ≅ hsBWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux1 d M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso ((hexRVar₁ (A ⊗ d.dual) A d.dual).symm) (assoc A d.dual (A ⊗ d.dual)))) _)))))

/-- A bookkeeping cell of step 4 (`Word.transport`). -/
noncomputable def hsBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ (𝟙 d.dual))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Word.assoc (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))))

/-- The word after step 4: `E8, bp, P, C1, M, bx, N, c63+b, E6, Ex`. -/
abbrev hsBWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 4: `M` across `bx` (its strand braided). -/
noncomputable def hsBStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord3 d M N P ≅ hsBWord4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux2 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))).symm ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))))

/-- A bookkeeping cell of step 5 (`Word.transport`). -/
noncomputable def hsBAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (N ⊗ₘ (𝟙 d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) ≅ (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (N ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual))))) :=
  Word.transport N (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (some d.dual))))))

/-- The word after step 5: `E8, bp, P, C1, M, N, bx, c63+b, E6, Ex`. -/
abbrev hsBWord5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 5: `N` across `bx` (its strand braided). -/
noncomputable def hsBStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord4 d M N P ≅ hsBWord5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl N) (((tensorFun B).mapId (d.dual, (A ⊗ d.dual))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, d.dual)).symm)))) ≪≫ (hsBAux3 d M N P).symm) _ ≪≫ α_ _ _ _))))))

/-- A bookkeeping cell of step 6 (`rebr`). -/
noncomputable def hsBAux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv A d.dual (A ⊗ d.dual)) ≫ (((assoc A d.dual (A ⊗ d.dual)) ≫ ((𝟙 A ⊗ₘ (braid d.dual (A ⊗ d.dual))) ≫ ((assocInv A (A ⊗ d.dual) d.dual) ≫ (((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual) ≫ (assoc (A ⊗ d.dual) A d.dual))))) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≅ ((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual)) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual))))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom d.dual)) (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)))))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))

/-- The word after step 6: `E8, bp, P, C1, M, N, bxa, bxb, c63+b, E6, Ex`. -/
abbrev hsBWord6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual)) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 6: hexagon split (HS) of `bx`: `(mA)` over the rest of its bundle. -/
noncomputable def hsBStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord5 d M N P ≅ hsBWord6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (whiskerRightIso (hexSVar₁ A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual))) ≪≫ (hsBAux4 d M N P)) _ ≪≫ α_ _ _ _)))))))

/-- A bookkeeping cell of step 7 (`rebr`). -/
noncomputable def hsBAux5 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≅ (((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ ((braid ((A ⊗ d.dual) ⊗ A) d.dual) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of step 7 (`rebr`). -/
noncomputable def hsBAux6 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) ≫ (((assoc (A ⊗ d.dual) A d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ (assoc d.dual (A ⊗ d.dual) A))))) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≅ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)))))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- The word after step 7: `E8, bp, P, C1, M, N, bxa, bxb, csa, csb, E6, Ex`. -/
abbrev hsBWord7 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual)) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 7: hexagon split (HS) of `c63+b`: `(pA e8A*)` over the rest of its bundle. -/
noncomputable def hsBStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord6 d M N P ≅ hsBWord7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((hsBAux5 d M N P) ≪≫ whiskerLeftIso ((assocInv A d.dual (A ⊗ d.dual)) ≫ (assocInv (A ⊗ d.dual) A d.dual)) (whiskerRightIso (hexSVar₁ (A ⊗ d.dual) A d.dual) (𝟙 d.dual ⊗ₘ (assoc A d.dual A))) ≪≫ (hsBAux6 d M N P)) _ ≪≫ α_ _ _ _)))))))))

/-- A bookkeeping cell of step 8 (`rebr`). -/
noncomputable def hsBAux7 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (assocInv A (A ⊗ d.dual) d.dual)) ≫ ((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual)) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) ≅ ((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (((assocInv A (A ⊗ d.dual) d.dual) ≫ (((braid A (A ⊗ d.dual)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (A ⊗ d.dual) A d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ (braid A d.dual)) ≫ (assocInv (A ⊗ d.dual) d.dual A))))) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of step 8 (`rebr`). -/
noncomputable def hsBAux8 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ ((braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A))))) ≅ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)))))

/-- The word after step 8: `E8, bp, P, C1, M, N, bxa, mid, csb, E6, Ex`. -/
abbrev hsBWord8 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ ((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 8: hexagon merge (HRm) of `bxb`, `csa`. -/
noncomputable def hsBStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord7 d M N P ≅ hsBWord8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux7 d M N P) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) (whiskerRightIso ((hexRVar₁ A (A ⊗ d.dual) d.dual).symm) ((assoc (A ⊗ d.dual) d.dual A) ≫ (assoc A d.dual (d.dual ⊗ A)))) ≪≫ (hsBAux8 d M N P)) _))))))))

/-- A bookkeeping cell of step 9 (`rebr`). -/
noncomputable def hsBAux9 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((braid A (A ⊗ (d.dual ⊗ d.dual))) ≫ ((assoc A (d.dual ⊗ d.dual) A) ≫ (𝟙 A ⊗ₘ (assoc d.dual d.dual A)))) ≫ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ (assocInv (A ⊗ d.dual) d.dual A)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ ((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (((braid A ((A ⊗ d.dual) ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of step 9 (`rebr`). -/
noncomputable def hsBAux10 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) ≫ (((𝟙 A ⊗ₘ (braid (A ⊗ d.dual) d.dual)) ≫ (braid A (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ ((𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))))

/-- The word after step 9: `E8, bp, P, C1, M, N, bxa, csb, mid, E6, Ex`. -/
abbrev hsBWord9 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 9: Yang–Baxter (NBr) of `mid`, `csb`. -/
noncomputable def hsBStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord8 d M N P ≅ hsBWord9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux9 d M N P) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv A d.dual d.dual)) (whiskerRightIso ((braidNat (𝟙 A) (braid (A ⊗ d.dual) d.dual)).symm) ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≪≫ (hsBAux10 d M N P)) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of step 10 (`rebr`). -/
noncomputable def hsBAux11 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual)))) ≅ ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ ((braid d.dual (A ⊗ d.dual)) ≫ (braid (A ⊗ d.dual) d.dual))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual))))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- A bookkeeping cell of step 10 (`rebr`). -/
noncomputable def hsBAux12 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≅ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))))) (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))

/-- The word after step 10: `E8, bp, P, C1, M, N, mid, E6, Ex`. -/
abbrev hsBWord10 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 10: syllepsis (NU): `bxa`, `csb` cancel. -/
noncomputable def hsBStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord9 d M N P ≅ hsBWord10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux11 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (whiskerRightIso (tlIso A (syllepsis d.dual (A ⊗ d.dual))) (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≪≫ (hsBAux12 d M N P)) _ ≪≫ λ_ _)))))))

/-- A bookkeeping cell of step 11 (`rebr`). -/
noncomputable def hsBAux13 (d : TwoDualizableData A) (M N P : A ⟶ A) : (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≅ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 ((d.dual ⊗ A) ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) :=
  rebr (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.id (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))

/-- A bookkeeping cell of step 11 (`rebr`). -/
noncomputable def hsBAux14 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ ((braid (d.dual ⊗ A) d.dual) ≫ (braid d.dual (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≅ ((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))

/-- The word after step 11: `E8, bp, P, C1, M, N, sya, syb, mid, E6, Ex`. -/
abbrev hsBWord11 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 11: syllepsis (NU⁻¹): `sya`, `syb` inserted before `mid`. -/
noncomputable def hsBStep11 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord10 d M N P ≅ hsBWord11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((λ_ _).symm ≪≫ whiskerRightIso ((hsBAux13 d M N P) ≪≫ whiskerLeftIso (𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) (whiskerRightIso (tlIso A ((syllepsis (d.dual ⊗ A) d.dual).symm)) (𝟙 A ⊗ₘ (assoc d.dual A d.dual))) ≪≫ (hsBAux14 d M N P)) _ ≪≫ α_ _ _ _)))))))

/-- A bookkeeping cell of step 12 (`rebr`). -/
noncomputable def hsBAux15 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))) ≫ ((braid A (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A))))) ≅ ((𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((𝟙 A ⊗ₘ (braid d.dual (d.dual ⊗ A))) ≫ (braid A ((d.dual ⊗ A) ⊗ d.dual))) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.braid (Obj.atom A) (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- A bookkeeping cell of step 12 (`rebr`). -/
noncomputable def hsBAux16 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))

/-- The word after step 12: `E8, bp, P, C1, M, N, sya, mid, syb, E6, Ex`. -/
abbrev hsBWord12 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ ((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 12: Yang–Baxter (NBr⁻¹) of `syb`, `mid`. -/
noncomputable def hsBStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord11 d M N P ≅ hsBWord12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux15 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) (whiskerRightIso (braidNat (𝟙 A) (braid d.dual (d.dual ⊗ A))) ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≪≫ (hsBAux16 d M N P)) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of step 13 (`rebr`). -/
noncomputable def hsBAux17 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≅ ((𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A))))) :=
  rebr (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))))

/-- A bookkeeping cell of step 13 (`rebr`). -/
noncomputable def hsBAux18 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ (((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual A (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ (braid A (d.dual ⊗ A))) ≫ (assocInv d.dual (d.dual ⊗ A) A))))) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A))))) ≅ ((((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A)))) :=
  rebr (Word.comp (Word.id (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)))))) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)))))

/-- The word after step 13: `E8, bp, P, C1, M, N, sya, mida, midb, syb, E6, Ex`. -/
abbrev hsBWord13 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 13: hexagon split (HR) of `mid`: its bundle under `(e8A*)` first. -/
noncomputable def hsBStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord12 d M N P ≅ hsBWord13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((hsBAux17 d M N P) ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) (whiskerRightIso (hexRVar₁ A d.dual (d.dual ⊗ A)) ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≪≫ (hsBAux18 d M N P)) _ ≪≫ α_ _ _ _))))))))

/-- A bookkeeping cell of step 14 (`rebr`). -/
noncomputable def hsBAux19 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 d.dual ⊗ₘ ((braid A (d.dual ⊗ A)) ≫ (assoc d.dual A A))) ≫ ((((𝟙 d.dual ⊗ₘ (assocInv d.dual A A)) ≫ (assocInv d.dual (d.dual ⊗ A) A)) ≫ ((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A)) ≫ ((assoc (d.dual ⊗ A) d.dual A) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assoc d.dual A (d.dual ⊗ A)) ≫ ((𝟙 d.dual ⊗ₘ (braid A (d.dual ⊗ A))) ≫ ((assocInv d.dual (d.dual ⊗ A) A) ≫ (((braid d.dual (d.dual ⊗ A)) ⊗ₘ 𝟙 A) ≫ (assoc (d.dual ⊗ A) d.dual A))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)))) (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom A)) (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of step 14 (`rebr`). -/
noncomputable def hsBAux20 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

/-- The word after step 14: `E8, bp, P, C1, M, N, sya, mida, bv, E6, Ex`. -/
abbrev hsBWord14 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 14: hexagon merge (HSm) of `midb`, `syb`. -/
noncomputable def hsBStep14 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord13 d M N P ≅ hsBWord14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux19 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ d.dual A (d.dual ⊗ A)).symm) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (hsBAux20 d M N P)) _)))))))))

/-- A bookkeeping cell of step 15 (`rebr`). -/
noncomputable def hsBAux21 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))) ≫ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (((assoc A (d.dual ⊗ A) d.dual) ≫ ((𝟙 A ⊗ₘ (braid (d.dual ⊗ A) d.dual)) ≫ ((assocInv A d.dual (d.dual ⊗ A)) ≫ (((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))))) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.comp (Word.assoc (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.whiskerL (Obj.atom A) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))))

/-- A bookkeeping cell of step 15 (`rebr`). -/
noncomputable def hsBAux22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ ((braid (A ⊗ (d.dual ⊗ A)) d.dual) ≫ (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) :=
  rebr (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.comp (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)) (Word.id (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))) (Word.assocInv (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.braid (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual)))

/-- The word after step 15: `E8, bp, P, C1, M, N, cs2, bv, E6, Ex`. -/
abbrev hsBWord15 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 15: hexagon merge (HSm) of `sya`, `mida`. -/
noncomputable def hsBStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord14 d M N P ≅ hsBWord15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((hsBAux21 d M N P) ≪≫ whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) (whiskerRightIso ((hexSVar₁ A (d.dual ⊗ A) d.dual).symm) (𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≪≫ (hsBAux22 d M N P)) _)))))))

/-- A bookkeeping cell of step 16 (`rebr`). -/
noncomputable def hsBAux23 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((assocInv d.dual A (d.dual ⊗ A)) ≫ (braid (d.dual ⊗ A) (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))) ≅ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) :=
  rebr (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))

/-- A bookkeeping cell of step 16 (`rebr`). -/
noncomputable def hsBAux24 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((assocInv d.dual A (d.dual ⊗ A)) ≫ (((assocInv (d.dual ⊗ A) d.dual A) ≫ (((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ ((𝟙 d.dual ⊗ₘ (braid (d.dual ⊗ A) A)) ≫ (assocInv d.dual A (d.dual ⊗ A)))))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≅ (((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A)))) :=
  rebr (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom A))))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom A)))))

/-- The word after step 16: `E8, bp, P, C1, M, N, cs2, bva, bvb, E6, Ex`. -/
abbrev hsBWord16 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A A) ≫ (braid (d.dual ⊗ A) A))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 16: hexagon split (HR) of `bv`: its bundle under `(c1A*)` first. -/
noncomputable def hsBStep16 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord15 d M N P ≅ hsBWord16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso ((hsBAux23 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ A)) (whiskerRightIso (hexRVar₁ (d.dual ⊗ A) d.dual A) (assoc d.dual A (d.dual ⊗ A))) ≪≫ (hsBAux24 d M N P)) _ ≪≫ α_ _ _ _))))))))

/-- The word after step 17: `E8, bp, P, C1, M, N, cs2, bva, E6, Ex`. -/
abbrev hsBWord17 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ ((((assocInv d.dual A (d.dual ⊗ A)) ≫ (assocInv (d.dual ⊗ A) d.dual A)) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 A)) ≫ ((assoc d.dual (d.dual ⊗ A) A) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A A)))) ≫ (𝟙 d.dual ⊗ₘ (assocInv d.dual A A ≫ (d.ev ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ d.ev

/-- Step 17: (B5)⁻¹ the sink `E6` absorbs `bvb` (slide back over `pA`). -/
noncomputable def hsBStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord16 d M N P ≅ hsBWord17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((tlComp₁₂ d.dual (slideOverTop d.ev A)).symm) _)))))))))

/-- The word after step 18: `E8, bp, P, C1, M, N, cs2, E6, Ex`. -/
abbrev hsBWord18 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ (assocInv A (d.dual ⊗ A) d.dual)) ≫ (braid (A ⊗ (d.dual ⊗ A)) d.dual)) ≫ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev

/-- Step 18: (B5)⁻¹ the sink `E6` absorbs `bva` (slide back over `c1A*`). -/
noncomputable def hsBStep18 (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord17 d M N P ≅ hsBWord18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((slideOverT d.ev d.dual A).symm) _))))))))

/-- The hand program's phase B as engine moves: the composite of the 18 steps. -/
noncomputable def hsB (d : TwoDualizableData A) (M N P : A ⟶ A) : hsBWord0 d M N P ≅ hsBWord18 d M N P :=
  hsBStep1 d M N P ≪≫
    hsBStep2 d M N P ≪≫
    hsBStep3 d M N P ≪≫
    hsBStep4 d M N P ≪≫
    hsBStep5 d M N P ≪≫
    hsBStep6 d M N P ≪≫
    hsBStep7 d M N P ≪≫
    hsBStep8 d M N P ≪≫
    hsBStep9 d M N P ≪≫
    hsBStep10 d M N P ≪≫
    hsBStep11 d M N P ≪≫
    hsBStep12 d M N P ≪≫
    hsBStep13 d M N P ≪≫
    hsBStep14 d M N P ≪≫
    hsBStep15 d M N P ≪≫
    hsBStep16 d M N P ≪≫
    hsBStep17 d M N P ≪≫
    hsBStep18 d M N P

end

end TwoDualizableData

end Cattrace
