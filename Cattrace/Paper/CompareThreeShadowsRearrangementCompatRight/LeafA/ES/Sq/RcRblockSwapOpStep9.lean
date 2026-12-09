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
import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep9` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR8` (κ of the word before) and `kR9` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [rcRblockSwapOpStep9] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 17 elementary moves (15 far commutations, 2 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word1 d M N P ≅ RcRSideALeaf.kR9Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word2 d M N P ≅ RcRSideALeaf.kR9Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) _ ≪≫ α_ _ _ _))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word4 d M N P ≅ RcRSideALeaf.kR9Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word5 d M N P ≅ RcRSideALeaf.kR9Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word6 d M N P ≅ RcRSideALeaf.kR9Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word7 d M N P ≅ RcRSideALeaf.kR9Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word8 d M N P ≅ RcRSideALeaf.kR9Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word9 d M N P ≅ RcRSideALeaf.kR9Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word10 d M N P ≅ RcRSideALeaf.kR9Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word11 d M N P ≅ RcRSideALeaf.kR9Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word12 d M N P ≅ RcRSideALeaf.kR9Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) _ ≪≫ α_ _ _ _)))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word14 d M N P ≅ RcRSideALeaf.kR9Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))) _ ≪≫ α_ _ _ _))))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word15 d M N P ≅ RcRSideALeaf.kR9Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))) _ ≪≫ α_ _ _ _))))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word16 d M N P ≅ RcRSideALeaf.kR9Word16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))) _ ≪≫ α_ _ _ _))))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word17 d M N P ≅ RcRSideALeaf.kR9Word17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))) _ ≪≫ α_ _ _ _))))))))

/-- A cell of the connecting run (`Eb` past `E6`). -/
noncomputable def rcRblockSwapOpStep9_aux_C16 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR8Word18 d M N P ≅ RcRSideALeaf.kR9Word18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))) _ ≪≫ α_ _ _ _))))))))

/-- Move 1: far commutation of the swaps at depths 5 and 8. -/
private theorem rcRblockSwapOpStep9_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9 d M N P).hom ≫ (RcRSideALeaf.kR9Step1 d M N P).hom = (RcRSideALeaf.kR8Step1 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C1 d M N P).hom := by
  simp only [rcRblockSwapOpStep9, RcRSideALeaf.kR9Step1, RcRSideALeaf.kR8Step1, rcRblockSwapOpStep9_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))
  exact T

/-- Move 2: far commutation of the swaps at depths 5 and 7. -/
private theorem rcRblockSwapOpStep9_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C1 d M N P).hom ≫ (RcRSideALeaf.kR9Step2 d M N P).hom = (RcRSideALeaf.kR8Step2 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C2 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C1, RcRSideALeaf.kR9Step2, RcRSideALeaf.kR8Step2, rcRblockSwapOpStep9_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))
  exact T

/-- Move 3: the hexagon of the three events at depths 5..7 (carrier m: srcBottomPast d.coev, forward reading). -/
private theorem rcRblockSwapOpStep9_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR8Step3 d M N P).hom ≫ (RcRSideALeaf.kR8Step4 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C3 d M N P).hom = (rcRblockSwapOpStep9_aux_C2 d M N P).hom ≫ (RcRSideALeaf.kR9Step3 d M N P).hom ≫ (RcRSideALeaf.kR9Step4 d M N P).hom := by
  have H := swap_rest_of (srcBottomPast_swap d.coev (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))
  simp only [rcRblockSwapOpStep9_aux_C2, RcRSideALeaf.kR9Step3, RcRSideALeaf.kR9Step4, RcRSideALeaf.kR8Step3, RcRSideALeaf.kR8Step4, rcRblockSwapOpStep9_aux_C3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (z)))))) H).symm

/-- Move 4: far commutation of the swaps at depths 6 and 4. -/
private theorem rcRblockSwapOpStep9_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C3 d M N P).hom ≫ (RcRSideALeaf.kR9Step5 d M N P).hom = (RcRSideALeaf.kR8Step5 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C4 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C3, RcRSideALeaf.kR9Step5, RcRSideALeaf.kR8Step5, rcRblockSwapOpStep9_aux_C4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 5: far commutation of the swaps at depths 6 and 3. -/
private theorem rcRblockSwapOpStep9_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C4 d M N P).hom ≫ (RcRSideALeaf.kR9Step6 d M N P).hom = (RcRSideALeaf.kR8Step6 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C5 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C4, RcRSideALeaf.kR9Step6, RcRSideALeaf.kR8Step6, rcRblockSwapOpStep9_aux_C5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 6: far commutation of the swaps at depths 6 and 2. -/
private theorem rcRblockSwapOpStep9_aux_m6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C5 d M N P).hom ≫ (RcRSideALeaf.kR9Step7 d M N P).hom = (RcRSideALeaf.kR8Step7 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C6 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C5, RcRSideALeaf.kR9Step7, RcRSideALeaf.kR8Step7, rcRblockSwapOpStep9_aux_C6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 7: far commutation of the swaps at depths 6 and 1. -/
private theorem rcRblockSwapOpStep9_aux_m7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C6 d M N P).hom ≫ (RcRSideALeaf.kR9Step8 d M N P).hom = (RcRSideALeaf.kR8Step8 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C7 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C6, RcRSideALeaf.kR9Step8, RcRSideALeaf.kR8Step8, rcRblockSwapOpStep9_aux_C7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 8: far commutation of the swaps at depths 6 and 0. -/
private theorem rcRblockSwapOpStep9_aux_m8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C7 d M N P).hom ≫ (RcRSideALeaf.kR9Step9 d M N P).hom = (RcRSideALeaf.kR8Step9 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C8 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C7, RcRSideALeaf.kR9Step9, RcRSideALeaf.kR8Step9, rcRblockSwapOpStep9_aux_C8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 9: far commutation of the swaps at depths 6 and 10. -/
private theorem rcRblockSwapOpStep9_aux_m9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C8 d M N P).hom ≫ (RcRSideALeaf.kR9Step10 d M N P).hom = (RcRSideALeaf.kR8Step10 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C9 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C8, RcRSideALeaf.kR9Step10, RcRSideALeaf.kR8Step10, rcRblockSwapOpStep9_aux_C9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom)))))
  exact T

/-- Move 10: far commutation of the swaps at depths 6 and 9. -/
private theorem rcRblockSwapOpStep9_aux_m10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C9 d M N P).hom ≫ (RcRSideALeaf.kR9Step11 d M N P).hom = (RcRSideALeaf.kR8Step11 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C10 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C9, RcRSideALeaf.kR9Step11, RcRSideALeaf.kR8Step11, rcRblockSwapOpStep9_aux_C10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom))))
  exact T

/-- Move 11: far commutation of the swaps at depths 6 and 8. -/
private theorem rcRblockSwapOpStep9_aux_m11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C10 d M N P).hom ≫ (RcRSideALeaf.kR9Step12 d M N P).hom = (RcRSideALeaf.kR8Step12 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C11 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C10, RcRSideALeaf.kR9Step12, RcRSideALeaf.kR8Step12, rcRblockSwapOpStep9_aux_C11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))
  exact T

/-- Move 12: the hexagon of the three events at depths 6..8 (carrier m: srcBottomPast d.evDual, forward reading). -/
private theorem rcRblockSwapOpStep9_aux_m12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR8Step13 d M N P).hom ≫ (RcRSideALeaf.kR8Step14 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C12 d M N P).hom = (rcRblockSwapOpStep9_aux_C11 d M N P).hom ≫ (RcRSideALeaf.kR9Step13 d M N P).hom ≫ (RcRSideALeaf.kR9Step14 d M N P).hom := by
  have H := swap_rest_of (tlComp_lift_swap A (srcBottomPast_swap d.evDual (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))
  simp only [rcRblockSwapOpStep9_aux_C11, RcRSideALeaf.kR9Step13, RcRSideALeaf.kR9Step14, RcRSideALeaf.kR8Step13, RcRSideALeaf.kR8Step14, rcRblockSwapOpStep9_aux_C12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (z))))))) H).symm

/-- Move 13: far commutation of the swaps at depths 7 and 5. -/
private theorem rcRblockSwapOpStep9_aux_m13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C12 d M N P).hom ≫ (RcRSideALeaf.kR9Step15 d M N P).hom = (RcRSideALeaf.kR8Step15 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C13 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C12, RcRSideALeaf.kR9Step15, RcRSideALeaf.kR8Step15, rcRblockSwapOpStep9_aux_C13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 14: far commutation of the swaps at depths 7 and 4. -/
private theorem rcRblockSwapOpStep9_aux_m14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C13 d M N P).hom ≫ (RcRSideALeaf.kR9Step16 d M N P).hom = (RcRSideALeaf.kR8Step16 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C14 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C13, RcRSideALeaf.kR9Step16, RcRSideALeaf.kR8Step16, rcRblockSwapOpStep9_aux_C14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 15: far commutation of the swaps at depths 7 and 3. -/
private theorem rcRblockSwapOpStep9_aux_m15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C14 d M N P).hom ≫ (RcRSideALeaf.kR9Step17 d M N P).hom = (RcRSideALeaf.kR8Step17 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C15 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C14, RcRSideALeaf.kR9Step17, RcRSideALeaf.kR8Step17, rcRblockSwapOpStep9_aux_C15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 16: far commutation of the swaps at depths 7 and 2. -/
private theorem rcRblockSwapOpStep9_aux_m16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C15 d M N P).hom ≫ (RcRSideALeaf.kR9Step18 d M N P).hom = (RcRSideALeaf.kR8Step18 d M N P).hom ≫ (rcRblockSwapOpStep9_aux_C16 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C15, RcRSideALeaf.kR9Step18, RcRSideALeaf.kR8Step18, rcRblockSwapOpStep9_aux_C16, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (z))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 17: far commutation of the swaps at depths 7 and 1. -/
private theorem rcRblockSwapOpStep9_aux_m17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9_aux_C16 d M N P).hom ≫ (RcRSideALeaf.kR9Step19 d M N P).hom = (RcRSideALeaf.kR8Step19 d M N P).hom ≫ (RcRSideALeaf.kR8Step20 d M N P).hom := by
  simp only [rcRblockSwapOpStep9_aux_C16, RcRSideALeaf.kR9Step19, RcRSideALeaf.kR8Step19, RcRSideALeaf.kR8Step20, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Position 20 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e20 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step20 d M N P).hom = (RcRSideALeaf.kR8Step21 d M N P).hom := rfl

/-- Position 21 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e21 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step21 d M N P).hom = (RcRSideALeaf.kR8Step22 d M N P).hom := rfl

/-- Position 22 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step22 d M N P).hom = (RcRSideALeaf.kR8Step23 d M N P).hom := rfl

/-- Position 23 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e23 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step23 d M N P).hom = (RcRSideALeaf.kR8Step24 d M N P).hom := rfl

/-- Position 24 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e24 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step24 d M N P).hom = (RcRSideALeaf.kR8Step25 d M N P).hom := rfl

/-- Position 25 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e25 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step25 d M N P).hom = (RcRSideALeaf.kR8Step26 d M N P).hom := rfl

/-- Position 26 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e26 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step26 d M N P).hom = (RcRSideALeaf.kR8Step27 d M N P).hom := rfl

/-- Position 27 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step27 d M N P).hom = (RcRSideALeaf.kR8Step28 d M N P).hom := rfl

/-- Position 28 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step28 d M N P).hom = (RcRSideALeaf.kR8Step29 d M N P).hom := rfl

/-- Position 29 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e29 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step29 d M N P).hom = (RcRSideALeaf.kR8Step30 d M N P).hom := rfl

/-- Position 30 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e30 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step30 d M N P).hom = (RcRSideALeaf.kR8Step31 d M N P).hom := rfl

/-- Position 31 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step31 d M N P).hom = (RcRSideALeaf.kR8Step32 d M N P).hom := rfl

/-- Position 32 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep9_aux_e32 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR9Step32 d M N P).hom = (RcRSideALeaf.kR8Step33 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('E6', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ey', 'E8'), ('E6', 'Eb'), ('M', 'Eb'), ('C1', 'Eb'), ('Ca', 'N'), ('E6', 'N'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('Ed', 'C7'), ('Ca', 'C7')], the side [('E6', 'Eb'), ('N', 'Cc'), ('Ca', 'Cc'), ('E6', 'Cc'), ('Eb', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('E6', 'E8'), ('Eb', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ey', 'E8'), ('M', 'Eb'), ('C1', 'Eb'), ('Ca', 'N'), ('E6', 'N'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('E6', 'P'), ('Ed', 'C7'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep9 d M N P).hom ≫ (RcRSideALeaf.kR9C d M N P).hom = (RcRSideALeaf.kR8C d M N P).hom := by
  simp only [RcRSideALeaf.kR8C, RcRSideALeaf.kR9C, Iso.trans_hom]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m1 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m2 d M N P)]
  rw [← reassoc_of% (rcRblockSwapOpStep9_aux_m3 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m4 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m5 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m6 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m7 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m8 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m9 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m10 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m11 d M N P)]
  rw [← reassoc_of% (rcRblockSwapOpStep9_aux_m12 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m13 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m14 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m15 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m16 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep9_aux_m17 d M N P)]
  rw [rcRblockSwapOpStep9_aux_e20 d M N P, rcRblockSwapOpStep9_aux_e21 d M N P, rcRblockSwapOpStep9_aux_e22 d M N P, rcRblockSwapOpStep9_aux_e23 d M N P, rcRblockSwapOpStep9_aux_e24 d M N P, rcRblockSwapOpStep9_aux_e25 d M N P, rcRblockSwapOpStep9_aux_e26 d M N P, rcRblockSwapOpStep9_aux_e27 d M N P, rcRblockSwapOpStep9_aux_e28 d M N P, rcRblockSwapOpStep9_aux_e29 d M N P, rcRblockSwapOpStep9_aux_e30 d M N P, rcRblockSwapOpStep9_aux_e31 d M N P, rcRblockSwapOpStep9_aux_e32 d M N P]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
