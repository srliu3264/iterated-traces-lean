import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRg1rAOpStep20` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL19` (κ of the word before) and `kL20` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcRg1rAOpStep20_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rAOpStep20 d M N P) := by
  unfold rcRg1rAOpStep20
  kit_closure

/-! ### The end bridge: the crossing moves/creations between the two end words (3 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcRg1rAOpStep20MBWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL20Word16 d M N P

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def ceRcRg1rAOpStep20MBAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) ≅ (((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))

/-- The word after step 1: `Cc, E8, Ey, C1, cross_C1_u8, M, b, bp, Eb, N, P, E6, C7, Ca, Ed, C2`. -/
abbrev ceRcRg1rAOpStep20MBWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 1: the crossing `cross_C1_u8` before the box `M` (box across crossing, read backwards). -/
noncomputable def ceRcRg1rAOpStep20MBStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcRg1rAOpStep20MBWord0 d M N P ≅ ceRcRg1rAOpStep20MBWord1 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (whiskerLeftIso ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (ceRcRg1rAOpStep20MBAux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))).symm

/-- A bookkeeping cell of step 2 (`rebr`). -/
noncomputable def ceRcRg1rAOpStep20MBAux2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≅ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) :=
  rebr (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))))) (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))))))

/-- The word after step 2: `Cc, E8, Ey, C1, cross_C1_u8, M, b, bp, Eb, N, P, E6, C7, Ca, Ed, C2`. -/
abbrev ceRcRg1rAOpStep20MBWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 2: respelling of `cross_C1_u8` (the bundle's object re-associated: rebr). -/
noncomputable def ceRcRg1rAOpStep20MBStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcRg1rAOpStep20MBWord1 d M N P ≅ ceRcRg1rAOpStep20MBWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlWhisk A (tlWhisk d.dual (tlWhisk A ((ceRcRg1rAOpStep20MBAux2 d M N P))))) _)))))

/-- The word after step 3: `Cc, E8, Ey, C1, M, b, bp, Eb, N, P, E6, C7, Ca, Ed, C2`. -/
abbrev ceRcRg1rAOpStep20MBWord3 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 3: `C1` un-jumps: its crossing `cross_C1_u8` absorbed (the jump read backwards). -/
noncomputable def ceRcRg1rAOpStep20MBStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcRg1rAOpStep20MBWord2 d M N P ≅ ceRcRg1rAOpStep20MBWord3 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev)))) _ ≪≫ α_ _ _ _))))).symm

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcRg1rAOpStep20MBStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcRg1rAOpStep20MBStep1 d M N P) := by
  unfold ceRcRg1rAOpStep20MBStep1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcRg1rAOpStep20MBStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcRg1rAOpStep20MBStep2 d M N P) := by
  unfold ceRcRg1rAOpStep20MBStep2
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcRg1rAOpStep20MBStep3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcRg1rAOpStep20MBStep3 d M N P) := by
  unfold ceRcRg1rAOpStep20MBStep3
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcRg1rAOpStep20 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL19Word14 d M N P = RcRSideALeaf.kL20Word16 d M N P := by
  have e := ((ceRcRg1rAOpStep20MBStep1_isCast d M N P).choose.trans ((ceRcRg1rAOpStep20MBStep2_isCast d M N P).choose.trans ((ceRcRg1rAOpStep20MBStep3_isCast d M N P).choose))).symm
  simp only [ceRcRg1rAOpStep20MBWord0, ceRcRg1rAOpStep20MBWord1, ceRcRg1rAOpStep20MBWord2, ceRcRg1rAOpStep20MBWord3, kL19Word14, kL20Word16, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R4Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R5Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R6Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R7Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R8Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R9Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R10Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R11Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

/-- A bookkeeping cell of a transposition (`Word.transport`). -/
noncomputable def tpRcRg1rAOpStep20R12Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ((M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) ≫ ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≅ (((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) ≫ ((𝟙 d.dual) ⊗ₘ (M ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) :=
  Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))))))

syntax "cc_rcRg1rAOpStep20" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcRg1rAOpStep20) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.merge_W; cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcRg1rAOpStep20; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcRg1rAOpStep20; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcRg1rAOpStep20; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcRg1rAOpStep20; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcRg1rAOpStep20)
      | (apply Cattrace.CastConj.comp_right; cc_rcRg1rAOpStep20))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('E6', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 2 common layers peeled, the prefix region of 3/4 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step1 d M N P).hom (RcRSideALeaf.kL20Step1 d M N P).hom := by
  have bR11 : IsCastIso (jumpUnderTop d.dual d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR11.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step1, kL20Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('M', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 2 common layers peeled, the prefix region of 1/2 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step3 d M N P).hom (RcRSideALeaf.kL20Step3 d M N P).hom := by
  have bR21 : IsCastIso (jumpUnderTop d.dual d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual d.dual) ≫ (braid (A ⊗ d.dual) d.dual))))) := by
    rw [CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR21.choose)))]
    try simp only [Category.assoc]
  simp only [kL19Step3, kL20Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_3: KIND-DIFF head — the same swap `('C1', 'Ey')` spelled by different bricks (κ(w): srctop/srctop/above, side: src/srctop/above): a DEPTH head for a source/sink (`star_core_g` with the source/sink as g₁, BraidSlide §7 rows `heq_srcEmptyPast_*`/`heq_srcBottomPast_*`), not a region transposition (('a jump at the pair', 'tpRcRg1rAOpStep20R3', 0, 2, 2); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcRg1rAOpStep20_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step4 d M N P).hom (RcRSideALeaf.kL20Step5 d M N P).hom := by
  have h := star_top_src_ins [A, d.dual, A] d.coev d.dual d.evDual
  simp only [nestComp₂₂, nestHom] at h
  have hinv := CastConj.inv (W := _) (e := whiskerRightIso _ _) (by simpa only [whiskerRightIso_hom] using h)
  simp only [whiskerRightIso_inv] at hinv
  unfold kL19Step4 kL20Step5
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, MonoidalBicategory.tlComp₂₂_symm]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.splice_eq_right ?_ (splice_after _ _ hinv)
  simp only [Category.assoc]

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('Ca', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 6/7 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step5 d M N P).hom (RcRSideALeaf.kL20Step7 d M N P).hom := by
  have bR41 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR42 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R4Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR41.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR42.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step5, kL20Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('C7', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 9/10 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step6 d M N P).hom (RcRSideALeaf.kL20Step8 d M N P).hom := by
  have bR51 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR52 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R5Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR51.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR52.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step6, kL20Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 8 (apply CastConj.merge_W)
  iterate 9 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('Ed', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 8/9 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step7 d M N P).hom (RcRSideALeaf.kL20Step9 d M N P).hom := by
  have bR61 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR62 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R6Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR61.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR62.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step7, kL20Step9, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 8 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 7/8 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step8 d M N P).hom (RcRSideALeaf.kL20Step10 d M N P).hom := by
  have bR71 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR72 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R7Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR71.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR72.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step8, kL20Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 7 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('Ed', 'C7')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 9/10 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step9 d M N P).hom (RcRSideALeaf.kL20Step11 d M N P).hom := by
  have bR81 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR82 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R8Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR81.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR82.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step9, kL20Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 8 (apply CastConj.merge_W)
  iterate 9 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('E6', 'Eb')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 4/5 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step11 d M N P).hom (RcRSideALeaf.kL20Step13 d M N P).hom := by
  have bR91 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR92 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R9Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR91.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR92.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step11, kL20Step13, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('E6', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 5/6 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step12 d M N P).hom (RcRSideALeaf.kL20Step14 d M N P).hom := by
  have bR101 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR102 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R10Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR101.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR102.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step12, kL20Step14, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 5 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('E6', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 6/7 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step13 d M N P).hom (RcRSideALeaf.kL20Step15 d M N P).hom := by
  have bR111 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR112 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R11Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR111.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR112.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step13, kL20Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('Ca', 'C7')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 8/9 letters merged). -/
theorem castSq_rcRg1rAOpStep20_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL19Step14 d M N P).hom (RcRSideALeaf.kL20Step16 d M N P).hom := by
  have bR121 : IsCastIso (jumpUnderStrand d.dual (d.dual ⊗ A) d.coev) := by
    kit_closure
  have bR122 : IsCastIso (whiskerLeftIso ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))) ≪≫ (tpRcRg1rAOpStep20R12Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))).symm ((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ ((assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc A d.dual (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt A (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR121.choose)))), CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR122.choose))))]
    try simp only [Category.assoc]
  simp only [kL19Step14, kL20Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 8 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep20
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcRg1rAOpStep20`** (engine kind `jump_under`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRg1rAOpStep20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep20 d M N P).hom ≫ (RcRSideALeaf.kL20C d M N P).hom = (RcRSideALeaf.kL19C d M N P).hom ≫ eqToHom (castEnd_rcRg1rAOpStep20 d M N P) := by
  simp only [kL19C, kL20C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL19C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRg1rAOpStep20_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head1 d M N P) (CastConj.cast_left (kL19Step2_isCast d M N P) (CastConj.comp_left (kL20Step2_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head2 d M N P) (CastConj.comp_left (kL20Step4_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head3 d M N P) (CastConj.comp_left (kL20Step6_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head4 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head5 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head6 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head7 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head8 d M N P) (CastConj.cast_left (kL19Step10_isCast d M N P) (CastConj.comp_left (kL20Step12_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head9 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head10 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep20_head11 d M N P) (castSq_rcRg1rAOpStep20_head12 d M N P))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
