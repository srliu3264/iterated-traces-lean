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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep17` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR16` (κ of the word before) and `kR17` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [rcRblockSwapOpStep17] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 19 elementary moves (17 far commutations, 2 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word2 d M N P ≅ RcRSideALeaf.kR17Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word3 d M N P ≅ RcRSideALeaf.kR17Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word4 d M N P ≅ RcRSideALeaf.kR17Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word5 d M N P ≅ RcRSideALeaf.kR17Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word6 d M N P ≅ RcRSideALeaf.kR17Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word7 d M N P ≅ RcRSideALeaf.kR17Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word8 d M N P ≅ RcRSideALeaf.kR17Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word9 d M N P ≅ RcRSideALeaf.kR17Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word10 d M N P ≅ RcRSideALeaf.kR17Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word12 d M N P ≅ RcRSideALeaf.kR17Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word13 d M N P ≅ RcRSideALeaf.kR17Word13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word14 d M N P ≅ RcRSideALeaf.kR17Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word15 d M N P ≅ RcRSideALeaf.kR17Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word16 d M N P ≅ RcRSideALeaf.kR17Word16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word17 d M N P ≅ RcRSideALeaf.kR17Word17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C16 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word18 d M N P ≅ RcRSideALeaf.kR17Word18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C17 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word19 d M N P ≅ RcRSideALeaf.kR17Word19 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`N` past `E6`). -/
noncomputable def rcRblockSwapOpStep17_aux_C18 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR16Word20 d M N P ≅ RcRSideALeaf.kR17Word20 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- Move 1: the hexagon of the three events at depths 7..9 (carrier m: srcBottomPast d.coev, forward reading). -/
private theorem rcRblockSwapOpStep17_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR16Step1 d M N P).hom ≫ (RcRSideALeaf.kR16Step2 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C1 d M N P).hom = (rcRblockSwapOpStep17 d M N P).hom ≫ (RcRSideALeaf.kR17Step1 d M N P).hom ≫ (RcRSideALeaf.kR17Step2 d M N P).hom := by
  have H := swap_rest_of (srcBottomPast_swap d.coev (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))
  simp only [rcRblockSwapOpStep17, RcRSideALeaf.kR17Step1, RcRSideALeaf.kR17Step2, RcRSideALeaf.kR16Step1, RcRSideALeaf.kR16Step2, rcRblockSwapOpStep17_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (z)))))))) H).symm

/-- Move 2: far commutation of the swaps at depths 8 and 6. -/
private theorem rcRblockSwapOpStep17_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C1 d M N P).hom ≫ (RcRSideALeaf.kR17Step3 d M N P).hom = (RcRSideALeaf.kR16Step3 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C2 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C1, RcRSideALeaf.kR17Step3, RcRSideALeaf.kR16Step3, rcRblockSwapOpStep17_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 3: far commutation of the swaps at depths 8 and 5. -/
private theorem rcRblockSwapOpStep17_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C2 d M N P).hom ≫ (RcRSideALeaf.kR17Step4 d M N P).hom = (RcRSideALeaf.kR16Step4 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C3 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C2, RcRSideALeaf.kR17Step4, RcRSideALeaf.kR16Step4, rcRblockSwapOpStep17_aux_C3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (z)))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 4: far commutation of the swaps at depths 8 and 4. -/
private theorem rcRblockSwapOpStep17_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C3 d M N P).hom ≫ (RcRSideALeaf.kR17Step5 d M N P).hom = (RcRSideALeaf.kR16Step5 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C4 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C3, RcRSideALeaf.kR17Step5, RcRSideALeaf.kR16Step5, rcRblockSwapOpStep17_aux_C4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 5: far commutation of the swaps at depths 8 and 3. -/
private theorem rcRblockSwapOpStep17_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C4 d M N P).hom ≫ (RcRSideALeaf.kR17Step6 d M N P).hom = (RcRSideALeaf.kR16Step6 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C5 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C4, RcRSideALeaf.kR17Step6, RcRSideALeaf.kR16Step6, rcRblockSwapOpStep17_aux_C5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 6: far commutation of the swaps at depths 8 and 2. -/
private theorem rcRblockSwapOpStep17_aux_m6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C5 d M N P).hom ≫ (RcRSideALeaf.kR17Step7 d M N P).hom = (RcRSideALeaf.kR16Step7 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C6 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C5, RcRSideALeaf.kR17Step7, RcRSideALeaf.kR16Step7, rcRblockSwapOpStep17_aux_C6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 7: far commutation of the swaps at depths 8 and 1. -/
private theorem rcRblockSwapOpStep17_aux_m7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C6 d M N P).hom ≫ (RcRSideALeaf.kR17Step8 d M N P).hom = (RcRSideALeaf.kR16Step8 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C7 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C6, RcRSideALeaf.kR17Step8, RcRSideALeaf.kR16Step8, rcRblockSwapOpStep17_aux_C7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 8: far commutation of the swaps at depths 8 and 0. -/
private theorem rcRblockSwapOpStep17_aux_m8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C7 d M N P).hom ≫ (RcRSideALeaf.kR17Step9 d M N P).hom = (RcRSideALeaf.kR16Step9 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C8 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C7, RcRSideALeaf.kR17Step9, RcRSideALeaf.kR16Step9, rcRblockSwapOpStep17_aux_C8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))
  exact T.symm

/-- Move 9: far commutation of the swaps at depths 8 and 10. -/
private theorem rcRblockSwapOpStep17_aux_m9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C8 d M N P).hom ≫ (RcRSideALeaf.kR17Step10 d M N P).hom = (RcRSideALeaf.kR16Step10 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C9 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C8, RcRSideALeaf.kR17Step10, RcRSideALeaf.kR16Step10, rcRblockSwapOpStep17_aux_C9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (z))))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom)))
  exact T

/-- Move 10: the hexagon of the three events at depths 8..10 (carrier m: srcBottomPast d.evDual, forward reading). -/
private theorem rcRblockSwapOpStep17_aux_m10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR16Step11 d M N P).hom ≫ (RcRSideALeaf.kR16Step12 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C10 d M N P).hom = (rcRblockSwapOpStep17_aux_C9 d M N P).hom ≫ (RcRSideALeaf.kR17Step11 d M N P).hom ≫ (RcRSideALeaf.kR17Step12 d M N P).hom := by
  have H := swap_rest_of (tlComp_lift_swap A (srcBottomPast_swap d.evDual (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))
  simp only [rcRblockSwapOpStep17_aux_C9, RcRSideALeaf.kR17Step11, RcRSideALeaf.kR17Step12, RcRSideALeaf.kR16Step11, RcRSideALeaf.kR16Step12, rcRblockSwapOpStep17_aux_C10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ◁ (z))))))))) H).symm

/-- Move 11: far commutation of the swaps at depths 9 and 7. -/
private theorem rcRblockSwapOpStep17_aux_m11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C10 d M N P).hom ≫ (RcRSideALeaf.kR17Step13 d M N P).hom = (RcRSideALeaf.kR16Step13 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C11 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C10, RcRSideALeaf.kR17Step13, RcRSideALeaf.kR16Step13, rcRblockSwapOpStep17_aux_C11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ (z)))))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual)))))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 12: far commutation of the swaps at depths 9 and 6. -/
private theorem rcRblockSwapOpStep17_aux_m12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C11 d M N P).hom ≫ (RcRSideALeaf.kR17Step14 d M N P).hom = (RcRSideALeaf.kR16Step14 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C12 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C11, RcRSideALeaf.kR17Step14, RcRSideALeaf.kR16Step14, rcRblockSwapOpStep17_aux_C12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 13: far commutation of the swaps at depths 9 and 5. -/
private theorem rcRblockSwapOpStep17_aux_m13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C12 d M N P).hom ≫ (RcRSideALeaf.kR17Step15 d M N P).hom = (RcRSideALeaf.kR16Step15 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C13 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C12, RcRSideALeaf.kR17Step15, RcRSideALeaf.kR16Step15, rcRblockSwapOpStep17_aux_C13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 14: far commutation of the swaps at depths 9 and 4. -/
private theorem rcRblockSwapOpStep17_aux_m14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C13 d M N P).hom ≫ (RcRSideALeaf.kR17Step16 d M N P).hom = (RcRSideALeaf.kR16Step16 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C14 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C13, RcRSideALeaf.kR17Step16, RcRSideALeaf.kR16Step16, rcRblockSwapOpStep17_aux_C14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 15: far commutation of the swaps at depths 9 and 3. -/
private theorem rcRblockSwapOpStep17_aux_m15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C14 d M N P).hom ≫ (RcRSideALeaf.kR17Step17 d M N P).hom = (RcRSideALeaf.kR16Step17 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C15 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C14, RcRSideALeaf.kR17Step17, RcRSideALeaf.kR16Step17, rcRblockSwapOpStep17_aux_C15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 16: far commutation of the swaps at depths 9 and 2. -/
private theorem rcRblockSwapOpStep17_aux_m16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C15 d M N P).hom ≫ (RcRSideALeaf.kR17Step18 d M N P).hom = (RcRSideALeaf.kR16Step18 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C16 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C15, RcRSideALeaf.kR17Step18, RcRSideALeaf.kR16Step18, rcRblockSwapOpStep17_aux_C16, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (z))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 17: far commutation of the swaps at depths 9 and 1. -/
private theorem rcRblockSwapOpStep17_aux_m17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C16 d M N P).hom ≫ (RcRSideALeaf.kR17Step19 d M N P).hom = (RcRSideALeaf.kR16Step19 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C17 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C16, RcRSideALeaf.kR17Step19, RcRSideALeaf.kR16Step19, rcRblockSwapOpStep17_aux_C17, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom)))))))))
  exact T.symm

/-- Move 18: far commutation of the swaps at depths 9 and 5. -/
private theorem rcRblockSwapOpStep17_aux_m18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C17 d M N P).hom ≫ (RcRSideALeaf.kR17Step20 d M N P).hom = (RcRSideALeaf.kR16Step20 d M N P).hom ≫ (rcRblockSwapOpStep17_aux_C18 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C17, RcRSideALeaf.kR17Step20, RcRSideALeaf.kR16Step20, rcRblockSwapOpStep17_aux_C18, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 19: far commutation of the swaps at depths 9 and 6. -/
private theorem rcRblockSwapOpStep17_aux_m19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17_aux_C18 d M N P).hom ≫ (RcRSideALeaf.kR17Step21 d M N P).hom = (RcRSideALeaf.kR16Step21 d M N P).hom ≫ (RcRSideALeaf.kR16Step22 d M N P).hom := by
  simp only [rcRblockSwapOpStep17_aux_C18, RcRSideALeaf.kR17Step21, RcRSideALeaf.kR16Step21, RcRSideALeaf.kR16Step22, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange N ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Position 22 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step22 d M N P).hom = (RcRSideALeaf.kR16Step23 d M N P).hom := rfl

/-- Position 23 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e23 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step23 d M N P).hom = (RcRSideALeaf.kR16Step24 d M N P).hom := rfl

/-- Position 24 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e24 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step24 d M N P).hom = (RcRSideALeaf.kR16Step25 d M N P).hom := rfl

/-- Position 25 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e25 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step25 d M N P).hom = (RcRSideALeaf.kR16Step26 d M N P).hom := rfl

/-- Position 26 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e26 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step26 d M N P).hom = (RcRSideALeaf.kR16Step27 d M N P).hom := rfl

/-- Position 27 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step27 d M N P).hom = (RcRSideALeaf.kR16Step28 d M N P).hom := rfl

/-- Position 28 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step28 d M N P).hom = (RcRSideALeaf.kR16Step29 d M N P).hom := rfl

/-- Position 29 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e29 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step29 d M N P).hom = (RcRSideALeaf.kR16Step30 d M N P).hom := rfl

/-- Position 30 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e30 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step30 d M N P).hom = (RcRSideALeaf.kR16Step31 d M N P).hom := rfl

/-- Position 31 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step31 d M N P).hom = (RcRSideALeaf.kR16Step32 d M N P).hom := rfl

/-- Position 32 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep17_aux_e32 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR17Step32 d M N P).hom = (RcRSideALeaf.kR16Step33 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('E6', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('E6', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ca', 'C1'), ('Ca', 'M'), ('E6', 'N'), ('Ca', 'N'), ('C7', 'P'), ('Ed', 'P'), ('E6', 'P'), ('Ca', 'P'), ('Ca', 'E6'), ('Ed', 'C7'), ('Ca', 'C7')], the side [('E6', 'N'), ('E6', 'Cc'), ('N', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('E6', 'E8'), ('N', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ca', 'C1'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('Ed', 'P'), ('E6', 'P'), ('Ca', 'P'), ('Ca', 'E6'), ('Ed', 'C7'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep17 d M N P).hom ≫ (RcRSideALeaf.kR17C d M N P).hom = (RcRSideALeaf.kR16C d M N P).hom := by
  simp only [RcRSideALeaf.kR16C, RcRSideALeaf.kR17C, Iso.trans_hom]
  rw [← reassoc_of% (rcRblockSwapOpStep17_aux_m1 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m2 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m3 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m4 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m5 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m6 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m7 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m8 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m9 d M N P)]
  rw [← reassoc_of% (rcRblockSwapOpStep17_aux_m10 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m11 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m12 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m13 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m14 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m15 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m16 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m17 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m18 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep17_aux_m19 d M N P)]
  rw [rcRblockSwapOpStep17_aux_e22 d M N P, rcRblockSwapOpStep17_aux_e23 d M N P, rcRblockSwapOpStep17_aux_e24 d M N P, rcRblockSwapOpStep17_aux_e25 d M N P, rcRblockSwapOpStep17_aux_e26 d M N P, rcRblockSwapOpStep17_aux_e27 d M N P, rcRblockSwapOpStep17_aux_e28 d M N P, rcRblockSwapOpStep17_aux_e29 d M N P, rcRblockSwapOpStep17_aux_e30 d M N P, rcRblockSwapOpStep17_aux_e31 d M N P, rcRblockSwapOpStep17_aux_e32 d M N P]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
