import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid
import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandStage.E
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R10
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R11
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R12
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R13
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R14
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R15
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R16
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R17
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R18
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R19
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R20
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R21
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R22
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R23
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R24
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R25
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R26
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R27
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R28
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R7
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R8
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.R9
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Words
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.WholeCells
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P35
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceMoves

/-!
# rcrRES: the κ-square of the cast step `rcgStep103` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR124` (κ of the word before) and `kR125` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcgStep103_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcgStep103 d M N P) := by
  unfold rcgStep103
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (6 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcgStep103MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR124Word9 d M N P

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def ceRcgStep103MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (d.TStar ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 d.dual) ⊗ₘ (d.TStar ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))))) :=
  Word.transport d.TStar (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))) (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))))))

/-- The word after step 1: `Cc, E8, Eb, M, N, P, piJa, Tstar, piJb, Ca, Ed, E6`. -/
abbrev ceRcgStep103MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 1: the crossing `piJa` before the box `Tstar` (box across crossing, read backwards). -/
noncomputable def ceRcgStep103MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcgStep103MAWord0 d M N P ≅ ceRcgStep103MAWord1 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.TStar) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (ceRcgStep103MAAux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl d.TStar) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))).symm

/-- A bookkeeping cell of step 2 (`Word.transport`). -/
noncomputable def ceRcgStep103MAAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (P ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 d.dual) ⊗ₘ (P ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))))) :=
  Word.transport P (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))) (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))))))

/-- The word after step 2: `Cc, E8, Eb, M, N, piJa, P, Tstar, piJb, Ca, Ed, E6`. -/
abbrev ceRcgStep103MAWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 2: the crossing `piJa` before the box `P` (box across crossing, read backwards). -/
noncomputable def ceRcgStep103MAStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcgStep103MAWord1 d M N P ≅ ceRcgStep103MAWord2 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (ceRcgStep103MAAux2 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _))))))).symm

/-- A bookkeeping cell of step 3 (`Word.transport`). -/
noncomputable def ceRcgStep103MAAux3 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))))) :=
  Word.transport ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))) (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Obj.atom (none : Option B))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))))))

/-- The word after step 3: `Cc, E8, Eb, M, piJa, N, P, Tstar, piJb, Ca, Ed, E6`. -/
abbrev ceRcgStep103MAWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 3: `piJa` past `N`. -/
noncomputable def ceRcgStep103MAStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcgStep103MAWord2 d M N P ≅ ceRcgStep103MAWord3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcgStep103MAAux3 d M N P)) _ ≪≫ α_ _ _ _)))))

/-- A bookkeeping cell of step 4 (`Word.transport`). -/
noncomputable def ceRcgStep103MAAux4 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))))) :=
  Word.transport M (Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))) (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))))))

/-- The word after step 4: `Cc, E8, Eb, piJa, M, N, P, Tstar, piJb, Ca, Ed, E6`. -/
abbrev ceRcgStep103MAWord4 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 4: the crossing `piJa` before the box `M` (box across crossing, read backwards). -/
noncomputable def ceRcgStep103MAStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcgStep103MAWord3 d M N P ≅ ceRcgStep103MAWord4 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) (tlWhisk d.dual (tlWhisk A ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (ceRcgStep103MAAux4 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _))))).symm

/-- A bookkeeping cell of step 5 (`Word.transport`). -/
noncomputable def ceRcgStep103MAAux5 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A))) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≅ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))) ≫ ((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 A) ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) :=
  Word.transport ((runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B)))) (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Obj.atom (none : Option B))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some A)) (Obj.atom (none : Option B))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some A)) (Obj.atom (none : Option B))))))))

/-- The word after step 5: `Cc, E8, piJa, Eb, M, N, P, Tstar, piJb, Ca, Ed, E6`. -/
abbrev ceRcgStep103MAWord5 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual)) ≫ ((assocInv A (d.dual ⊗ A) d.dual) ≫ (((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ ((assoc (d.dual ⊗ A) A d.dual) ≫ (assoc d.dual A (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 5: `piJa` past `Eb`. -/
noncomputable def ceRcgStep103MAStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcgStep103MAWord4 d M N P ≅ ceRcgStep103MAWord5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((ceRcgStep103MAAux5 d M N P)) _ ≪≫ α_ _ _ _)))

/-- The word after step 6: `Cc, E8, Eb, M, N, P, Tstar, piJb, Ca, Ed, E6`. -/
abbrev ceRcgStep103MAWord6 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc d.dual A (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((assocInv (A ⊗ d.dual) d.dual A) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 A) ≫ ((assoc d.dual (A ⊗ d.dual) A) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual A)))))))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ A)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A))) ≫ lunit (A ⊗ (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ d.ev

/-- Step 6: `E8` un-jumps: its crossing `piJa` absorbed (the jump read backwards). -/
noncomputable def ceRcgStep103MAStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcgStep103MAWord5 d M N P ≅ ceRcgStep103MAWord6 d M N P :=
  (whiskerLeftIso _ ((whiskerRightIso (jumpOverStrand A d.dual d.evDual) _ ≪≫ α_ _ _ _))).symm

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcgStep103MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcgStep103MAStep1 d M N P) := by
  unfold ceRcgStep103MAStep1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcgStep103MAStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcgStep103MAStep2 d M N P) := by
  unfold ceRcgStep103MAStep2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcgStep103MAStep3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcgStep103MAStep3 d M N P) := by
  unfold ceRcgStep103MAStep3
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcgStep103MAStep4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcgStep103MAStep4 d M N P) := by
  unfold ceRcgStep103MAStep4
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcgStep103MAStep5_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcgStep103MAStep5 d M N P) := by
  unfold ceRcgStep103MAStep5
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcgStep103MAStep6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcgStep103MAStep6 d M N P) := by
  unfold ceRcgStep103MAStep6
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcgStep103 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR124Word9 d M N P = RcrRES.kR125Word4 d M N P := by
  have e := (ceRcgStep103MAStep1_isCast d M N P).choose.trans ((ceRcgStep103MAStep2_isCast d M N P).choose.trans ((ceRcgStep103MAStep3_isCast d M N P).choose.trans ((ceRcgStep103MAStep4_isCast d M N P).choose.trans ((ceRcgStep103MAStep5_isCast d M N P).choose.trans ((ceRcgStep103MAStep6_isCast d M N P).choose)))))
  simp only [ceRcgStep103MAWord0, ceRcgStep103MAWord1, ceRcgStep103MAWord2, ceRcgStep103MAWord3, ceRcgStep103MAWord4, ceRcgStep103MAWord5, ceRcgStep103MAWord6, kR124Word9, kR125Word4, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- **κ-square of the cast step `rcgStep103`** (engine kind `inv_jump_over`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcgStep103 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep103 d M N P).hom ≫ (RcrRES.kR125C d M N P).hom = (RcrRES.kR124C d M N P).hom ≫ eqToHom (castEnd_rcgStep103 d M N P) := by
  simp only [kR124C, kR125C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (rcgStep103_isCast d M N P) (IsCast.comp (kR125Step1_isCast d M N P) (IsCast.comp (kR125Step2_isCast d M N P) (IsCast.comp (kR125Step3_isCast d M N P) (kR125Step4_isCast d M N P))))) (IsCast.comp (IsCast.comp (kR124Step1_isCast d M N P) (IsCast.comp (kR124Step2_isCast d M N P) (IsCast.comp (kR124Step3_isCast d M N P) (IsCast.comp (kR124Step4_isCast d M N P) (IsCast.comp (kR124Step5_isCast d M N P) (IsCast.comp (kR124Step6_isCast d M N P) (IsCast.comp (kR124Step7_isCast d M N P) (IsCast.comp (kR124Step8_isCast d M N P) (kR124Step9_isCast d M N P))))))))) (IsCast.eqToHom _))


end

end RcrRES

end TwoDualizableData

end Cattrace
