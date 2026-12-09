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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep29` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR28` (κ of the word before) and `kR29` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [rcRblockSwapOpStep29] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 5 elementary moves (5 far commutations, 0 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`E8` past `E6`). -/
noncomputable def rcRblockSwapOpStep29_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR28Word1 d M N P ≅ RcRSideALeaf.kR29Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _)))))))))))

/-- A cell of the connecting run (`E8` past `E6`). -/
noncomputable def rcRblockSwapOpStep29_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR28Word2 d M N P ≅ RcRSideALeaf.kR29Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _)))))))))))

/-- A cell of the connecting run (`E8` past `E6`). -/
noncomputable def rcRblockSwapOpStep29_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR28Word3 d M N P ≅ RcRSideALeaf.kR29Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _)))))))))))

/-- A cell of the connecting run (`E8` past `E6`). -/
noncomputable def rcRblockSwapOpStep29_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR28Word4 d M N P ≅ RcRSideALeaf.kR29Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _)))))))))))

/-- Move 1: far commutation of the swaps at depths 10 and 4. -/
private theorem rcRblockSwapOpStep29_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep29 d M N P).hom ≫ (RcRSideALeaf.kR29Step1 d M N P).hom = (RcRSideALeaf.kR28Step1 d M N P).hom ≫ (rcRblockSwapOpStep29_aux_C1 d M N P).hom := by
  simp only [rcRblockSwapOpStep29, RcRSideALeaf.kR29Step1, RcRSideALeaf.kR28Step1, rcRblockSwapOpStep29_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 2: far commutation of the swaps at depths 10 and 3. -/
private theorem rcRblockSwapOpStep29_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep29_aux_C1 d M N P).hom ≫ (RcRSideALeaf.kR29Step2 d M N P).hom = (RcRSideALeaf.kR28Step2 d M N P).hom ≫ (rcRblockSwapOpStep29_aux_C2 d M N P).hom := by
  simp only [rcRblockSwapOpStep29_aux_C1, RcRSideALeaf.kR29Step2, RcRSideALeaf.kR28Step2, rcRblockSwapOpStep29_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 3: far commutation of the swaps at depths 10 and 2. -/
private theorem rcRblockSwapOpStep29_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep29_aux_C2 d M N P).hom ≫ (RcRSideALeaf.kR29Step3 d M N P).hom = (RcRSideALeaf.kR28Step3 d M N P).hom ≫ (rcRblockSwapOpStep29_aux_C3 d M N P).hom := by
  simp only [rcRblockSwapOpStep29_aux_C2, RcRSideALeaf.kR29Step3, RcRSideALeaf.kR28Step3, rcRblockSwapOpStep29_aux_C3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom)))))))))
  exact T.symm

/-- Move 4: far commutation of the swaps at depths 10 and 1. -/
private theorem rcRblockSwapOpStep29_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep29_aux_C3 d M N P).hom ≫ (RcRSideALeaf.kR29Step4 d M N P).hom = (RcRSideALeaf.kR28Step4 d M N P).hom ≫ (rcRblockSwapOpStep29_aux_C4 d M N P).hom := by
  simp only [rcRblockSwapOpStep29_aux_C3, RcRSideALeaf.kR29Step4, RcRSideALeaf.kR28Step4, rcRblockSwapOpStep29_aux_C4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom))))))))))
  exact T.symm

/-- Move 5: far commutation of the swaps at depths 10 and 0. -/
private theorem rcRblockSwapOpStep29_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep29_aux_C4 d M N P).hom ≫ (RcRSideALeaf.kR29Step5 d M N P).hom = (RcRSideALeaf.kR28Step5 d M N P).hom ≫ (RcRSideALeaf.kR28Step6 d M N P).hom := by
  simp only [rcRblockSwapOpStep29_aux_C4, RcRSideALeaf.kR29Step5, RcRSideALeaf.kR28Step5, RcRSideALeaf.kR28Step6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom)))))))))))
  exact T.symm

/-- Position 6 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e6 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step6 d M N P).hom = (RcRSideALeaf.kR28Step7 d M N P).hom := rfl

/-- Position 7 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e7 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step7 d M N P).hom = (RcRSideALeaf.kR28Step8 d M N P).hom := rfl

/-- Position 8 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e8 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step8 d M N P).hom = (RcRSideALeaf.kR28Step9 d M N P).hom := rfl

/-- Position 9 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e9 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step9 d M N P).hom = (RcRSideALeaf.kR28Step10 d M N P).hom := rfl

/-- Position 10 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e10 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step10 d M N P).hom = (RcRSideALeaf.kR28Step11 d M N P).hom := rfl

/-- Position 11 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e11 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step11 d M N P).hom = (RcRSideALeaf.kR28Step12 d M N P).hom := rfl

/-- Position 12 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e12 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step12 d M N P).hom = (RcRSideALeaf.kR28Step13 d M N P).hom := rfl

/-- Position 13 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e13 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step13 d M N P).hom = (RcRSideALeaf.kR28Step14 d M N P).hom := rfl

/-- Position 14 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e14 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step14 d M N P).hom = (RcRSideALeaf.kR28Step15 d M N P).hom := rfl

/-- Position 15 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e15 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step15 d M N P).hom = (RcRSideALeaf.kR28Step16 d M N P).hom := rfl

/-- Position 16 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e16 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step16 d M N P).hom = (RcRSideALeaf.kR28Step17 d M N P).hom := rfl

/-- Position 17 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e17 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step17 d M N P).hom = (RcRSideALeaf.kR28Step18 d M N P).hom := rfl

/-- Position 18 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e18 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step18 d M N P).hom = (RcRSideALeaf.kR28Step19 d M N P).hom := rfl

/-- Position 19 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e19 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step19 d M N P).hom = (RcRSideALeaf.kR28Step20 d M N P).hom := rfl

/-- Position 20 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e20 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step20 d M N P).hom = (RcRSideALeaf.kR28Step21 d M N P).hom := rfl

/-- Position 21 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e21 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step21 d M N P).hom = (RcRSideALeaf.kR28Step22 d M N P).hom := rfl

/-- Position 22 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step22 d M N P).hom = (RcRSideALeaf.kR28Step23 d M N P).hom := rfl

/-- Position 23 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e23 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step23 d M N P).hom = (RcRSideALeaf.kR28Step24 d M N P).hom := rfl

/-- Position 24 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e24 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step24 d M N P).hom = (RcRSideALeaf.kR28Step25 d M N P).hom := rfl

/-- Position 25 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e25 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step25 d M N P).hom = (RcRSideALeaf.kR28Step26 d M N P).hom := rfl

/-- Position 26 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e26 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step26 d M N P).hom = (RcRSideALeaf.kR28Step27 d M N P).hom := rfl

/-- Position 27 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step27 d M N P).hom = (RcRSideALeaf.kR28Step28 d M N P).hom := rfl

/-- Position 28 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step28 d M N P).hom = (RcRSideALeaf.kR28Step29 d M N P).hom := rfl

/-- Position 29 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e29 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step29 d M N P).hom = (RcRSideALeaf.kR28Step30 d M N P).hom := rfl

/-- Position 30 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e30 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step30 d M N P).hom = (RcRSideALeaf.kR28Step31 d M N P).hom := rfl

/-- Position 31 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step31 d M N P).hom = (RcRSideALeaf.kR28Step32 d M N P).hom := rfl

/-- Position 32 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep29_aux_e32 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR29Step32 d M N P).hom = (RcRSideALeaf.kR28Step33 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('E6', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('E6', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6'), ('Ed', 'C7'), ('Ca', 'E6'), ('Ca', 'C7')], the side [('E6', 'E8'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('M', 'E8'), ('C1', 'E8'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('E6', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6'), ('Ed', 'C7'), ('Ca', 'E6'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep29 d M N P).hom ≫ (RcRSideALeaf.kR29C d M N P).hom = (RcRSideALeaf.kR28C d M N P).hom := by
  simp only [RcRSideALeaf.kR28C, RcRSideALeaf.kR29C, Iso.trans_hom]
  rw [reassoc_of% (rcRblockSwapOpStep29_aux_m1 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep29_aux_m2 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep29_aux_m3 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep29_aux_m4 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep29_aux_m5 d M N P)]
  rw [rcRblockSwapOpStep29_aux_e6 d M N P, rcRblockSwapOpStep29_aux_e7 d M N P, rcRblockSwapOpStep29_aux_e8 d M N P, rcRblockSwapOpStep29_aux_e9 d M N P, rcRblockSwapOpStep29_aux_e10 d M N P, rcRblockSwapOpStep29_aux_e11 d M N P, rcRblockSwapOpStep29_aux_e12 d M N P, rcRblockSwapOpStep29_aux_e13 d M N P, rcRblockSwapOpStep29_aux_e14 d M N P, rcRblockSwapOpStep29_aux_e15 d M N P, rcRblockSwapOpStep29_aux_e16 d M N P, rcRblockSwapOpStep29_aux_e17 d M N P, rcRblockSwapOpStep29_aux_e18 d M N P, rcRblockSwapOpStep29_aux_e19 d M N P, rcRblockSwapOpStep29_aux_e20 d M N P, rcRblockSwapOpStep29_aux_e21 d M N P, rcRblockSwapOpStep29_aux_e22 d M N P, rcRblockSwapOpStep29_aux_e23 d M N P, rcRblockSwapOpStep29_aux_e24 d M N P, rcRblockSwapOpStep29_aux_e25 d M N P, rcRblockSwapOpStep29_aux_e26 d M N P, rcRblockSwapOpStep29_aux_e27 d M N P, rcRblockSwapOpStep29_aux_e28 d M N P, rcRblockSwapOpStep29_aux_e29 d M N P, rcRblockSwapOpStep29_aux_e30 d M N P, rcRblockSwapOpStep29_aux_e31 d M N P, rcRblockSwapOpStep29_aux_e32 d M N P]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
