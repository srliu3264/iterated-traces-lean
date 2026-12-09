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
# rcR_sideA_leaf: the κ-square of the Σ step `pentRPreStep1` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR44` (κ of the word before) and `kR45` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [pentRPreStep1] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 22 elementary moves (20 far commutations, 2 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word1 d M N P ≅ RcRSideALeaf.kR45Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word2 d M N P ≅ RcRSideALeaf.kR45Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word3 d M N P ≅ RcRSideALeaf.kR45Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word4 d M N P ≅ RcRSideALeaf.kR45Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word5 d M N P ≅ RcRSideALeaf.kR45Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word6 d M N P ≅ RcRSideALeaf.kR45Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word7 d M N P ≅ RcRSideALeaf.kR45Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word8 d M N P ≅ RcRSideALeaf.kR45Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word9 d M N P ≅ RcRSideALeaf.kR45Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word10 d M N P ≅ RcRSideALeaf.kR45Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word11 d M N P ≅ RcRSideALeaf.kR45Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word12 d M N P ≅ RcRSideALeaf.kR45Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) _ ≪≫ α_ _ _ _)))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word14 d M N P ≅ RcRSideALeaf.kR45Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word15 d M N P ≅ RcRSideALeaf.kR45Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word16 d M N P ≅ RcRSideALeaf.kR45Word16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C16 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word17 d M N P ≅ RcRSideALeaf.kR45Word17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C17 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word18 d M N P ≅ RcRSideALeaf.kR45Word18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C18 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word20 d M N P ≅ RcRSideALeaf.kR45Word20 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _)))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C19 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word21 d M N P ≅ RcRSideALeaf.kR45Word21 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _)))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C20 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word22 d M N P ≅ RcRSideALeaf.kR45Word22 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _)))))))))))

/-- A cell of the connecting run (`P` past `C7`). -/
noncomputable def pentRPreStep1_aux_C21 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR44Word23 d M N P ≅ RcRSideALeaf.kR45Word23 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) _ ≪≫ α_ _ _ _)))))))))))

/-- The side run's bookkeeping cell `kR45Aux1` is κ(w)'s `kR44Aux1` (identical texts). -/
private theorem pentRPreStep1_aux_eA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR45Aux1 d M N P = RcRSideALeaf.kR44Aux1 d M N P := rfl

/-- The side run's bookkeeping cell `kR45Aux2` is κ(w)'s `kR44Aux2` (identical texts). -/
private theorem pentRPreStep1_aux_eA2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR45Aux2 d M N P = RcRSideALeaf.kR44Aux2 d M N P := rfl

/-- The side run's bookkeeping cell `kR45Aux3` is κ(w)'s `kR44Aux3` (identical texts). -/
private theorem pentRPreStep1_aux_eA3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR45Aux3 d M N P = RcRSideALeaf.kR44Aux3 d M N P := rfl

/-- The side run's bookkeeping cell `kR45Aux4` is κ(w)'s `kR44Aux4` (identical texts). -/
private theorem pentRPreStep1_aux_eA4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR45Aux4 d M N P = RcRSideALeaf.kR44Aux4 d M N P := rfl

/-- Move 1: far commutation of the swaps at depths 8 and 4. -/
private theorem pentRPreStep1_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1 d M N P).hom ≫ (RcRSideALeaf.kR45Step1 d M N P).hom = (RcRSideALeaf.kR44Step1 d M N P).hom ≫ (pentRPreStep1_aux_C1 d M N P).hom := by
  simp only [pentRPreStep1, RcRSideALeaf.kR45Step1, RcRSideALeaf.kR44Step1, pentRPreStep1_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 2: far commutation of the swaps at depths 8 and 3. -/
private theorem pentRPreStep1_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C1 d M N P).hom ≫ (RcRSideALeaf.kR45Step2 d M N P).hom = (RcRSideALeaf.kR44Step2 d M N P).hom ≫ (pentRPreStep1_aux_C2 d M N P).hom := by
  simp only [pentRPreStep1_aux_C1, RcRSideALeaf.kR45Step2, RcRSideALeaf.kR44Step2, pentRPreStep1_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 3: far commutation of the swaps at depths 8 and 2. -/
private theorem pentRPreStep1_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C2 d M N P).hom ≫ (RcRSideALeaf.kR45Step3 d M N P).hom = (RcRSideALeaf.kR44Step3 d M N P).hom ≫ (pentRPreStep1_aux_C3 d M N P).hom := by
  simp only [pentRPreStep1_aux_C2, RcRSideALeaf.kR45Step3, RcRSideALeaf.kR44Step3, pentRPreStep1_aux_C3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 4: far commutation of the swaps at depths 8 and 1. -/
private theorem pentRPreStep1_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C3 d M N P).hom ≫ (RcRSideALeaf.kR45Step4 d M N P).hom = (RcRSideALeaf.kR44Step4 d M N P).hom ≫ (pentRPreStep1_aux_C4 d M N P).hom := by
  simp only [pentRPreStep1_aux_C3, RcRSideALeaf.kR45Step4, RcRSideALeaf.kR44Step4, pentRPreStep1_aux_C4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 5: far commutation of the swaps at depths 8 and 0. -/
private theorem pentRPreStep1_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C4 d M N P).hom ≫ (RcRSideALeaf.kR45Step5 d M N P).hom = (RcRSideALeaf.kR44Step5 d M N P).hom ≫ (pentRPreStep1_aux_C5 d M N P).hom := by
  simp only [pentRPreStep1_aux_C4, RcRSideALeaf.kR45Step5, RcRSideALeaf.kR44Step5, pentRPreStep1_aux_C5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))))))
  exact T.symm

/-- Move 6: far commutation of the swaps at depths 8 and 6. -/
private theorem pentRPreStep1_aux_m6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C5 d M N P).hom ≫ (RcRSideALeaf.kR45Step6 d M N P).hom = (RcRSideALeaf.kR44Step6 d M N P).hom ≫ (pentRPreStep1_aux_C6 d M N P).hom := by
  simp only [pentRPreStep1_aux_C5, RcRSideALeaf.kR45Step6, RcRSideALeaf.kR44Step6, pentRPreStep1_aux_C6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 7: far commutation of the swaps at depths 8 and 5. -/
private theorem pentRPreStep1_aux_m7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C6 d M N P).hom ≫ (RcRSideALeaf.kR45Step7 d M N P).hom = (RcRSideALeaf.kR44Step7 d M N P).hom ≫ (pentRPreStep1_aux_C7 d M N P).hom := by
  simp only [pentRPreStep1_aux_C6, RcRSideALeaf.kR45Step7, RcRSideALeaf.kR44Step7, pentRPreStep1_aux_C7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 8: far commutation of the swaps at depths 8 and 4. -/
private theorem pentRPreStep1_aux_m8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C7 d M N P).hom ≫ (RcRSideALeaf.kR45Step8 d M N P).hom = (RcRSideALeaf.kR44Step8 d M N P).hom ≫ (pentRPreStep1_aux_C8 d M N P).hom := by
  simp only [pentRPreStep1_aux_C7, RcRSideALeaf.kR45Step8, RcRSideALeaf.kR44Step8, pentRPreStep1_aux_C8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 9: far commutation of the swaps at depths 8 and 3. -/
private theorem pentRPreStep1_aux_m9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C8 d M N P).hom ≫ (RcRSideALeaf.kR45Step9 d M N P).hom = (RcRSideALeaf.kR44Step9 d M N P).hom ≫ (pentRPreStep1_aux_C9 d M N P).hom := by
  simp only [pentRPreStep1_aux_C8, RcRSideALeaf.kR45Step9, RcRSideALeaf.kR44Step9, pentRPreStep1_aux_C9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 10: far commutation of the swaps at depths 8 and 2. -/
private theorem pentRPreStep1_aux_m10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C9 d M N P).hom ≫ (RcRSideALeaf.kR45Step10 d M N P).hom = (RcRSideALeaf.kR44Step10 d M N P).hom ≫ (pentRPreStep1_aux_C10 d M N P).hom := by
  simp only [pentRPreStep1_aux_C9, RcRSideALeaf.kR45Step10, RcRSideALeaf.kR44Step10, pentRPreStep1_aux_C10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (z))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 11: far commutation of the swaps at depths 8 and 1. -/
private theorem pentRPreStep1_aux_m11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C10 d M N P).hom ≫ (RcRSideALeaf.kR45Step11 d M N P).hom = (RcRSideALeaf.kR44Step11 d M N P).hom ≫ (pentRPreStep1_aux_C11 d M N P).hom := by
  simp only [pentRPreStep1_aux_C10, RcRSideALeaf.kR45Step11, RcRSideALeaf.kR44Step11, pentRPreStep1_aux_C11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (((α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 12: far commutation of the swaps at depths 8 and 10. -/
private theorem pentRPreStep1_aux_m12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C11 d M N P).hom ≫ (RcRSideALeaf.kR45Step12 d M N P).hom = (RcRSideALeaf.kR44Step12 d M N P).hom ≫ (pentRPreStep1_aux_C12 d M N P).hom := by
  simp only [pentRPreStep1_aux_C11, RcRSideALeaf.kR45Step12, RcRSideALeaf.kR44Step12, pentRPreStep1_aux_C12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (z))))))))) (sigma_far_comm ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm) (((α_ _ _ _).inv ≫ (sinkSrcSwapAbove d.coevDual d.coev).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom)))
  simp only [Iso.symm_hom] at T
  exact T

/-- Move 13: the hexagon of the three events at depths 8..10 (carrier m: srcBottomPast d.coev, forward reading). -/
private theorem pentRPreStep1_aux_m13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR44Step13 d M N P).hom ≫ (RcRSideALeaf.kR44Step14 d M N P).hom ≫ (pentRPreStep1_aux_C13 d M N P).hom = (pentRPreStep1_aux_C12 d M N P).hom ≫ (RcRSideALeaf.kR45Step13 d M N P).hom ≫ (RcRSideALeaf.kR45Step14 d M N P).hom := by
  have H := swap_rest_of (srcBottomPast_swap d.coev ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm)) ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev))))
  simp only [tlComp₂₂_symm, Iso.symm_hom] at H
  simp only [pentRPreStep1_aux_C12, RcRSideALeaf.kR45Step13, RcRSideALeaf.kR45Step14, RcRSideALeaf.kR44Step13, RcRSideALeaf.kR44Step14, pentRPreStep1_aux_C13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, tlComp₂₂_symm]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (z))))))))) H).symm

/-- Move 14: far commutation of the swaps at depths 9 and 7. -/
private theorem pentRPreStep1_aux_m14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C13 d M N P).hom ≫ (RcRSideALeaf.kR45Step15 d M N P).hom = (RcRSideALeaf.kR44Step15 d M N P).hom ≫ (pentRPreStep1_aux_C14 d M N P).hom := by
  simp only [pentRPreStep1_aux_C13, RcRSideALeaf.kR45Step15, RcRSideALeaf.kR44Step15, pentRPreStep1_aux_C14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ (z)))))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev)))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 15: far commutation of the swaps at depths 9 and 6. -/
private theorem pentRPreStep1_aux_m15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C14 d M N P).hom ≫ (RcRSideALeaf.kR45Step16 d M N P).hom = (RcRSideALeaf.kR44Step16 d M N P).hom ≫ (pentRPreStep1_aux_C15 d M N P).hom := by
  simp only [pentRPreStep1_aux_C14, RcRSideALeaf.kR45Step16, RcRSideALeaf.kR44Step16, pentRPreStep1_aux_C15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ (z))))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev)))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 16: far commutation of the swaps at depths 9 and 5. -/
private theorem pentRPreStep1_aux_m16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C15 d M N P).hom ≫ (RcRSideALeaf.kR45Step17 d M N P).hom = (RcRSideALeaf.kR44Step17 d M N P).hom ≫ (pentRPreStep1_aux_C16 d M N P).hom := by
  simp only [pentRPreStep1_aux_C15, RcRSideALeaf.kR45Step17, RcRSideALeaf.kR44Step17, pentRPreStep1_aux_C16, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ (z)))))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ ((braid A d.dual) ≫ (d.ev)))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 17: far commutation of the swaps at depths 9 and 11. -/
private theorem pentRPreStep1_aux_m17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C16 d M N P).hom ≫ (RcRSideALeaf.kR45Step18 d M N P).hom = (RcRSideALeaf.kR44Step18 d M N P).hom ≫ (pentRPreStep1_aux_C17 d M N P).hom := by
  simp only [pentRPreStep1_aux_C16, RcRSideALeaf.kR45Step18, RcRSideALeaf.kR44Step18, pentRPreStep1_aux_C17, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (z)))))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) (((α_ _ _ _).inv ≫ (blockInterchange M ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)).hom ▷ ((braid A d.dual) ≫ (d.ev)) ≫ (α_ _ _ _).hom)))
  exact T

/-- Move 18: the hexagon of the three events at depths 9..11 (carrier m: blockInterchange M, forward reading). -/
private theorem pentRPreStep1_aux_m18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR44Step19 d M N P).hom ≫ (RcRSideALeaf.kR44Step20 d M N P).hom ≫ (pentRPreStep1_aux_C18 d M N P).hom = (pentRPreStep1_aux_C17 d M N P).hom ≫ (RcRSideALeaf.kR45Step19 d M N P).hom ≫ (RcRSideALeaf.kR45Step20 d M N P).hom := by
  have H := swap_rest_of (blockInterchange_paste_swapH M (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))) ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))
  simp only [tlComp₂₂_symm, Iso.symm_hom] at H
  simp only [pentRPreStep1_aux_C17, RcRSideALeaf.kR45Step19, RcRSideALeaf.kR45Step20, RcRSideALeaf.kR44Step19, RcRSideALeaf.kR44Step20, pentRPreStep1_aux_C18, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, tlComp₂₂_symm]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (z)))))))))) H).symm

/-- Move 19: far commutation of the swaps at depths 10 and 8. -/
private theorem pentRPreStep1_aux_m19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C18 d M N P).hom ≫ (RcRSideALeaf.kR45Step21 d M N P).hom = (RcRSideALeaf.kR44Step21 d M N P).hom ≫ (pentRPreStep1_aux_C19 d M N P).hom := by
  simp only [pentRPreStep1_aux_C18, RcRSideALeaf.kR45Step21, RcRSideALeaf.kR44Step21, pentRPreStep1_aux_C19, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ◁ (z))))))))) (sigma_far_comm (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom)))
  exact T.symm

/-- Move 20: far commutation of the swaps at depths 10 and 7. -/
private theorem pentRPreStep1_aux_m20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C19 d M N P).hom ≫ (RcRSideALeaf.kR45Step22 d M N P).hom = (RcRSideALeaf.kR44Step22 d M N P).hom ≫ (pentRPreStep1_aux_C20 d M N P).hom := by
  simp only [pentRPreStep1_aux_C19, RcRSideALeaf.kR45Step22, RcRSideALeaf.kR44Step22, pentRPreStep1_aux_C20, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))))) ◁ (z)))))))) (sigma_far_comm (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Move 21: far commutation of the swaps at depths 10 and 6. -/
private theorem pentRPreStep1_aux_m21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C20 d M N P).hom ≫ (RcRSideALeaf.kR45Step23 d M N P).hom = (RcRSideALeaf.kR44Step23 d M N P).hom ≫ (pentRPreStep1_aux_C21 d M N P).hom := by
  simp only [pentRPreStep1_aux_C20, RcRSideALeaf.kR45Step23, RcRSideALeaf.kR44Step23, pentRPreStep1_aux_C21, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ (z))))))) (sigma_far_comm (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 22: far commutation of the swaps at depths 10 and 7. -/
private theorem pentRPreStep1_aux_m22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1_aux_C21 d M N P).hom ≫ (RcRSideALeaf.kR45Step24 d M N P).hom = (RcRSideALeaf.kR44Step24 d M N P).hom ≫ (RcRSideALeaf.kR44Step25 d M N P).hom := by
  simp only [pentRPreStep1_aux_C21, RcRSideALeaf.kR45Step24, RcRSideALeaf.kR44Step24, RcRSideALeaf.kR44Step25, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ◁ (z)))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (N ⊗ₘ 𝟙 d.dual)).symm))))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).symm))).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))) ≫ (α_ _ _ _).hom))))
  exact T.symm

/-- Position 25 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e25 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step25 d M N P).hom = (RcRSideALeaf.kR44Step26 d M N P).hom := rfl

/-- Position 26 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e26 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step26 d M N P).hom = (RcRSideALeaf.kR44Step27 d M N P).hom := rfl

/-- Position 27 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step27 d M N P).hom = (RcRSideALeaf.kR44Step28 d M N P).hom := rfl

/-- Position 28 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step28 d M N P).hom = (RcRSideALeaf.kR44Step29 d M N P).hom := rfl

/-- Position 29 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e29 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step29 d M N P).hom = (RcRSideALeaf.kR44Step30 d M N P).hom := rfl

/-- Position 30 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e30 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step30 d M N P).hom = (RcRSideALeaf.kR44Step31 d M N P).hom := rfl

/-- Position 31 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step31 d M N P).hom = (RcRSideALeaf.kR44Step32 d M N P).hom := rfl

/-- Position 32 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e32 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step32 d M N P).hom = (RcRSideALeaf.kR44Step33 d M N P).hom := rfl

/-- Position 33 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e33 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step33 d M N P).hom = (RcRSideALeaf.kR44Step34 d M N P).hom := rfl

/-- Position 34 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e34 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step34 d M N P).hom = (RcRSideALeaf.kR44Step35 d M N P).hom := rfl

/-- Position 35 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e35 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step35 d M N P).hom = (RcRSideALeaf.kR44Step36 d M N P).hom := rfl

/-- Position 36 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem pentRPreStep1_aux_e36 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR45Step36 d M N P).hom = (RcRSideALeaf.kR44Step37 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('C2', 'C1'), ('P', 'C1'), ('C7', 'C1'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('C2', 'M'), ('P', 'M'), ('C7', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('C2', 'E6'), ('Ed', 'C7'), ('Ed', 'E6'), ('C7', 'E6'), ('Ca', 'E6'), ('Ca', 'C7')], the side [('C7', 'P'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('C2', 'C1'), ('C7', 'C1'), ('P', 'C1'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('C2', 'M'), ('C7', 'M'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('C2', 'E6'), ('Ed', 'C7'), ('Ed', 'E6'), ('C7', 'E6'), ('Ca', 'E6'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_pentRPreStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRPreStep1 d M N P).hom ≫ (RcRSideALeaf.kR45C d M N P).hom = (RcRSideALeaf.kR44C d M N P).hom := by
  simp only [RcRSideALeaf.kR44C, RcRSideALeaf.kR45C, Iso.trans_hom]
  rw [reassoc_of% (pentRPreStep1_aux_m1 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m2 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m3 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m4 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m5 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m6 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m7 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m8 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m9 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m10 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m11 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m12 d M N P)]
  rw [← reassoc_of% (pentRPreStep1_aux_m13 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m14 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m15 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m16 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m17 d M N P)]
  rw [← reassoc_of% (pentRPreStep1_aux_m18 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m19 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m20 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m21 d M N P)]
  rw [reassoc_of% (pentRPreStep1_aux_m22 d M N P)]
  rw [pentRPreStep1_aux_e25 d M N P, pentRPreStep1_aux_e26 d M N P, pentRPreStep1_aux_e27 d M N P, pentRPreStep1_aux_e28 d M N P, pentRPreStep1_aux_e29 d M N P, pentRPreStep1_aux_e30 d M N P, pentRPreStep1_aux_e31 d M N P, pentRPreStep1_aux_e32 d M N P, pentRPreStep1_aux_e33 d M N P, pentRPreStep1_aux_e34 d M N P, pentRPreStep1_aux_e35 d M N P, pentRPreStep1_aux_e36 d M N P]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
