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
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep28` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR27` (κ of the word before) and `kR28` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (`Ed`, `C1`) at the intermediate words of κ(w) = `kR27`, each a 2-cell `kR27Word_j ⟶ kR28Word_j`; it meets its undo (`kR28Step16`) and cancels. -/

/-- The carried swap (`Ed`, `C1`) at `kR27Word1`. -/
noncomputable def rcRblockSwapOpStep28_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word1 d M N P ≅ RcRSideALeaf.kR28Word1 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word2`. -/
noncomputable def rcRblockSwapOpStep28_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word2 d M N P ≅ RcRSideALeaf.kR28Word2 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (whiskerLeftIso (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word3`. -/
noncomputable def rcRblockSwapOpStep28_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word3 d M N P ≅ RcRSideALeaf.kR28Word3 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word4`. -/
noncomputable def rcRblockSwapOpStep28_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word4 d M N P ≅ RcRSideALeaf.kR28Word4 d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word5`. -/
noncomputable def rcRblockSwapOpStep28_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word5 d M N P ≅ RcRSideALeaf.kR28Word5 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word6`. -/
noncomputable def rcRblockSwapOpStep28_aux_S6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word6 d M N P ≅ RcRSideALeaf.kR28Word6 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word7`. -/
noncomputable def rcRblockSwapOpStep28_aux_S7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word7 d M N P ≅ RcRSideALeaf.kR28Word7 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word8`. -/
noncomputable def rcRblockSwapOpStep28_aux_S8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word8 d M N P ≅ RcRSideALeaf.kR28Word8 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≪≫ α_ _ _ _)))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word10`. -/
noncomputable def rcRblockSwapOpStep28_aux_S10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word10 d M N P ≅ RcRSideALeaf.kR28Word10 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≪≫ α_ _ _ _))))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word11`. -/
noncomputable def rcRblockSwapOpStep28_aux_S11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word11 d M N P ≅ RcRSideALeaf.kR28Word11 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≪≫ α_ _ _ _))))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word12`. -/
noncomputable def rcRblockSwapOpStep28_aux_S12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word12 d M N P ≅ RcRSideALeaf.kR28Word12 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≪≫ α_ _ _ _))))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word13`. -/
noncomputable def rcRblockSwapOpStep28_aux_S13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word13 d M N P ≅ RcRSideALeaf.kR28Word13 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≪≫ α_ _ _ _))))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word14`. -/
noncomputable def rcRblockSwapOpStep28_aux_S14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word14 d M N P ≅ RcRSideALeaf.kR28Word14 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≪≫ α_ _ _ _))))))))

/-- The carried swap (`Ed`, `C1`) at `kR27Word15`. -/
noncomputable def rcRblockSwapOpStep28_aux_S15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR27Word15 d M N P ≅ RcRSideALeaf.kR28Word15 d M N P :=
  whiskerLeftIso d.coev (whiskerLeftIso (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≪≫ α_ _ _ _))))))))

/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('E6', 'E8'), ('M', 'E8'), ('Ed', 'E8'), ('C1', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('N', 'C1'), ('Ca', 'C1'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('E6', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6'), ('Ed', 'C7'), ('Ca', 'E6'), ('Ca', 'C7')], the side [('C1', 'Ed'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('E6', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('E6', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6'), ('Ed', 'C7'), ('Ca', 'E6'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep28 d M N P).hom ≫ (RcRSideALeaf.kR28C d M N P).hom = (RcRSideALeaf.kR27C d M N P).hom := by
  have far1 : (rcRblockSwapOpStep28 d M N P).hom ≫ (RcRSideALeaf.kR28Step1 d M N P).hom = (RcRSideALeaf.kR27Step1 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S1 d M N P).hom := by
    simp only [rcRblockSwapOpStep28, rcRblockSwapOpStep28_aux_S1, RcRSideALeaf.kR27Step1, RcRSideALeaf.kR28Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far2 : (rcRblockSwapOpStep28_aux_S1 d M N P).hom ≫ (RcRSideALeaf.kR28Step2 d M N P).hom = (RcRSideALeaf.kR27Step2 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S2 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S1, rcRblockSwapOpStep28_aux_S2, RcRSideALeaf.kR27Step2, RcRSideALeaf.kR28Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far3 : (rcRblockSwapOpStep28_aux_S2 d M N P).hom ≫ (RcRSideALeaf.kR28Step3 d M N P).hom = (RcRSideALeaf.kR27Step3 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S3 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S2, rcRblockSwapOpStep28_aux_S3, RcRSideALeaf.kR27Step3, RcRSideALeaf.kR28Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far4 : (rcRblockSwapOpStep28_aux_S3 d M N P).hom ≫ (RcRSideALeaf.kR28Step4 d M N P).hom = (RcRSideALeaf.kR27Step4 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S4 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S3, rcRblockSwapOpStep28_aux_S4, RcRSideALeaf.kR27Step4, RcRSideALeaf.kR28Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far5 : (rcRblockSwapOpStep28_aux_S4 d M N P).hom ≫ (RcRSideALeaf.kR28Step5 d M N P).hom = (RcRSideALeaf.kR27Step5 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S5 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S4, rcRblockSwapOpStep28_aux_S5, RcRSideALeaf.kR27Step5, RcRSideALeaf.kR28Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far6 : (rcRblockSwapOpStep28_aux_S5 d M N P).hom ≫ (RcRSideALeaf.kR28Step6 d M N P).hom = (RcRSideALeaf.kR27Step6 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S6 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S5, rcRblockSwapOpStep28_aux_S6, RcRSideALeaf.kR27Step6, RcRSideALeaf.kR28Step6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far7 : (rcRblockSwapOpStep28_aux_S6 d M N P).hom ≫ (RcRSideALeaf.kR28Step7 d M N P).hom = (RcRSideALeaf.kR27Step7 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S7 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S6, rcRblockSwapOpStep28_aux_S7, RcRSideALeaf.kR27Step7, RcRSideALeaf.kR28Step7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid A d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far8 : (rcRblockSwapOpStep28_aux_S7 d M N P).hom ≫ (RcRSideALeaf.kR28Step8 d M N P).hom = (RcRSideALeaf.kR27Step8 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S8 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S7, rcRblockSwapOpStep28_aux_S8, RcRSideALeaf.kR27Step8, RcRSideALeaf.kR28Step8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have hex9 : (RcRSideALeaf.kR27Step9 d M N P).hom ≫ (RcRSideALeaf.kR27Step10 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S10 d M N P).hom = (rcRblockSwapOpStep28_aux_S8 d M N P).hom ≫ (RcRSideALeaf.kR28Step9 d M N P).hom ≫ (RcRSideALeaf.kR28Step10 d M N P).hom := by
    have H := swap_rest_of (tlComp_lift_swap A (srcBottomPast_swap d.evDual (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))
    simp only [rcRblockSwapOpStep28_aux_S8, rcRblockSwapOpStep28_aux_S10, RcRSideALeaf.kR27Step9, RcRSideALeaf.kR27Step10, RcRSideALeaf.kR28Step9, RcRSideALeaf.kR28Step10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    try simp only [Category.assoc]
    try simp only [Category.assoc] at H
    exact congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) H.symm
  have far11 : (rcRblockSwapOpStep28_aux_S10 d M N P).hom ≫ (RcRSideALeaf.kR28Step11 d M N P).hom = (RcRSideALeaf.kR27Step11 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S11 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S10, rcRblockSwapOpStep28_aux_S11, RcRSideALeaf.kR27Step11, RcRSideALeaf.kR28Step11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far12 : (rcRblockSwapOpStep28_aux_S11 d M N P).hom ≫ (RcRSideALeaf.kR28Step12 d M N P).hom = (RcRSideALeaf.kR27Step12 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S12 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S11, rcRblockSwapOpStep28_aux_S12, RcRSideALeaf.kR27Step12, RcRSideALeaf.kR28Step12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far13 : (rcRblockSwapOpStep28_aux_S12 d M N P).hom ≫ (RcRSideALeaf.kR28Step13 d M N P).hom = (RcRSideALeaf.kR27Step13 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S13 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S12, rcRblockSwapOpStep28_aux_S13, RcRSideALeaf.kR27Step13, RcRSideALeaf.kR28Step13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far14 : (rcRblockSwapOpStep28_aux_S13 d M N P).hom ≫ (RcRSideALeaf.kR28Step14 d M N P).hom = (RcRSideALeaf.kR27Step14 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S14 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S13, rcRblockSwapOpStep28_aux_S14, RcRSideALeaf.kR27Step14, RcRSideALeaf.kR28Step14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (z))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have far15 : (rcRblockSwapOpStep28_aux_S14 d M N P).hom ≫ (RcRSideALeaf.kR28Step15 d M N P).hom = (RcRSideALeaf.kR27Step15 d M N P).hom ≫ (rcRblockSwapOpStep28_aux_S15 d M N P).hom := by
    simp only [rcRblockSwapOpStep28_aux_S14, rcRblockSwapOpStep28_aux_S15, RcRSideALeaf.kR27Step15, RcRSideALeaf.kR28Step15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T.symm
  have canc : (rcRblockSwapOpStep28_aux_S15 d M N P).hom ≫ (RcRSideALeaf.kR28Step16 d M N P).hom = 𝟙 _ := by
    simp only [rcRblockSwapOpStep28_aux_S15, RcRSideALeaf.kR28Step16, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    simp only [tlComp₂₂_symm, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Bicategory.hom_inv_whiskerRight_assoc, Bicategory.inv_hom_whiskerRight_assoc, Bicategory.hom_inv_whiskerRight, Bicategory.inv_hom_whiskerRight, Bicategory.whiskerLeft_hom_inv_assoc, Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.whiskerLeft_hom_inv, Bicategory.whiskerLeft_inv_hom, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  have e17 : (RcRSideALeaf.kR28Step17 d M N P).hom = (RcRSideALeaf.kR27Step16 d M N P).hom := rfl
  have e18 : (RcRSideALeaf.kR28Step18 d M N P).hom = (RcRSideALeaf.kR27Step17 d M N P).hom := rfl
  have e19 : (RcRSideALeaf.kR28Step19 d M N P).hom = (RcRSideALeaf.kR27Step18 d M N P).hom := rfl
  have e20 : (RcRSideALeaf.kR28Step20 d M N P).hom = (RcRSideALeaf.kR27Step19 d M N P).hom := rfl
  have e21 : (RcRSideALeaf.kR28Step21 d M N P).hom = (RcRSideALeaf.kR27Step20 d M N P).hom := rfl
  have e22 : (RcRSideALeaf.kR28Step22 d M N P).hom = (RcRSideALeaf.kR27Step21 d M N P).hom := rfl
  have e23 : (RcRSideALeaf.kR28Step23 d M N P).hom = (RcRSideALeaf.kR27Step22 d M N P).hom := rfl
  have e24 : (RcRSideALeaf.kR28Step24 d M N P).hom = (RcRSideALeaf.kR27Step23 d M N P).hom := rfl
  have e25 : (RcRSideALeaf.kR28Step25 d M N P).hom = (RcRSideALeaf.kR27Step24 d M N P).hom := rfl
  have e26 : (RcRSideALeaf.kR28Step26 d M N P).hom = (RcRSideALeaf.kR27Step25 d M N P).hom := rfl
  have e27 : (RcRSideALeaf.kR28Step27 d M N P).hom = (RcRSideALeaf.kR27Step26 d M N P).hom := rfl
  have e28 : (RcRSideALeaf.kR28Step28 d M N P).hom = (RcRSideALeaf.kR27Step27 d M N P).hom := rfl
  have e29 : (RcRSideALeaf.kR28Step29 d M N P).hom = (RcRSideALeaf.kR27Step28 d M N P).hom := rfl
  have e30 : (RcRSideALeaf.kR28Step30 d M N P).hom = (RcRSideALeaf.kR27Step29 d M N P).hom := rfl
  have e31 : (RcRSideALeaf.kR28Step31 d M N P).hom = (RcRSideALeaf.kR27Step30 d M N P).hom := rfl
  have e32 : (RcRSideALeaf.kR28Step32 d M N P).hom = (RcRSideALeaf.kR27Step31 d M N P).hom := rfl
  have e33 : (RcRSideALeaf.kR28Step33 d M N P).hom = (RcRSideALeaf.kR27Step32 d M N P).hom := rfl
  simp only [RcRSideALeaf.kR27C, RcRSideALeaf.kR28C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [reassoc_of% far4]
  rw [reassoc_of% far5]
  rw [reassoc_of% far6]
  rw [reassoc_of% far7]
  rw [reassoc_of% far8]
  rw [← reassoc_of% hex9]
  rw [reassoc_of% far11]
  rw [reassoc_of% far12]
  rw [reassoc_of% far13]
  rw [reassoc_of% far14]
  rw [reassoc_of% far15]
  rw [reassoc_of% canc]
  rw [e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
