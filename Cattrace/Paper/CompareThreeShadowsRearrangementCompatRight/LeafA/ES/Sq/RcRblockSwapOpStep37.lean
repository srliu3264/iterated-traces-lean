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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep37` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR36` (κ of the word before) and `kR37` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [rcRblockSwapOpStep37] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 20 elementary moves (20 far commutations, 0 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word1 d M N P ≅ RcRSideALeaf.kR37Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word2 d M N P ≅ RcRSideALeaf.kR37Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word3 d M N P ≅ RcRSideALeaf.kR37Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word4 d M N P ≅ RcRSideALeaf.kR37Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word5 d M N P ≅ RcRSideALeaf.kR37Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word6 d M N P ≅ RcRSideALeaf.kR37Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word7 d M N P ≅ RcRSideALeaf.kR37Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word8 d M N P ≅ RcRSideALeaf.kR37Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word9 d M N P ≅ RcRSideALeaf.kR37Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word10 d M N P ≅ RcRSideALeaf.kR37Word10 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word11 d M N P ≅ RcRSideALeaf.kR37Word11 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word12 d M N P ≅ RcRSideALeaf.kR37Word12 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word13 d M N P ≅ RcRSideALeaf.kR37Word13 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word14 d M N P ≅ RcRSideALeaf.kR37Word14 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word15 d M N P ≅ RcRSideALeaf.kR37Word15 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C16 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word16 d M N P ≅ RcRSideALeaf.kR37Word16 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C17 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word17 d M N P ≅ RcRSideALeaf.kR37Word17 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C18 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word18 d M N P ≅ RcRSideALeaf.kR37Word18 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- A cell of the connecting run (`P` past `E6`). -/
noncomputable def rcRblockSwapOpStep37_aux_C19 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR36Word19 d M N P ≅ RcRSideALeaf.kR37Word19 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) _ ≪≫ α_ _ _ _)))))))))))))

/-- Move 1: far commutation of the swaps at depths 12 and 4. -/
private theorem rcRblockSwapOpStep37_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37 d M N P).hom ≫ (RcRSideALeaf.kR37Step1 d M N P).hom = (RcRSideALeaf.kR36Step1 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C1 d M N P).hom := by
  simp only [rcRblockSwapOpStep37, RcRSideALeaf.kR37Step1, RcRSideALeaf.kR36Step1, rcRblockSwapOpStep37_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))))
  exact T.symm

/-- Move 2: far commutation of the swaps at depths 12 and 3. -/
private theorem rcRblockSwapOpStep37_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C1 d M N P).hom ≫ (RcRSideALeaf.kR37Step2 d M N P).hom = (RcRSideALeaf.kR36Step2 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C2 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C1, RcRSideALeaf.kR37Step2, RcRSideALeaf.kR36Step2, rcRblockSwapOpStep37_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))))))
  exact T.symm

/-- Move 3: far commutation of the swaps at depths 12 and 2. -/
private theorem rcRblockSwapOpStep37_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C2 d M N P).hom ≫ (RcRSideALeaf.kR37Step3 d M N P).hom = (RcRSideALeaf.kR36Step3 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C3 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C2, RcRSideALeaf.kR37Step3, RcRSideALeaf.kR36Step3, rcRblockSwapOpStep37_aux_C3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))))))
  exact T.symm

/-- Move 4: far commutation of the swaps at depths 12 and 1. -/
private theorem rcRblockSwapOpStep37_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C3 d M N P).hom ≫ (RcRSideALeaf.kR37Step4 d M N P).hom = (RcRSideALeaf.kR36Step4 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C4 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C3, RcRSideALeaf.kR37Step4, RcRSideALeaf.kR36Step4, rcRblockSwapOpStep37_aux_C4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))))))))
  exact T.symm

/-- Move 5: far commutation of the swaps at depths 12 and 0. -/
private theorem rcRblockSwapOpStep37_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C4 d M N P).hom ≫ (RcRSideALeaf.kR37Step5 d M N P).hom = (RcRSideALeaf.kR36Step5 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C5 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C4, RcRSideALeaf.kR37Step5, RcRSideALeaf.kR36Step5, rcRblockSwapOpStep37_aux_C5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))))))))
  exact T.symm

/-- Move 6: far commutation of the swaps at depths 12 and 6. -/
private theorem rcRblockSwapOpStep37_aux_m6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C5 d M N P).hom ≫ (RcRSideALeaf.kR37Step6 d M N P).hom = (RcRSideALeaf.kR36Step6 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C6 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C5, RcRSideALeaf.kR37Step6, RcRSideALeaf.kR36Step6, rcRblockSwapOpStep37_aux_C6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 7: far commutation of the swaps at depths 12 and 5. -/
private theorem rcRblockSwapOpStep37_aux_m7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C6 d M N P).hom ≫ (RcRSideALeaf.kR37Step7 d M N P).hom = (RcRSideALeaf.kR36Step7 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C7 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C6, RcRSideALeaf.kR37Step7, RcRSideALeaf.kR36Step7, rcRblockSwapOpStep37_aux_C7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 8: far commutation of the swaps at depths 12 and 4. -/
private theorem rcRblockSwapOpStep37_aux_m8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C7 d M N P).hom ≫ (RcRSideALeaf.kR37Step8 d M N P).hom = (RcRSideALeaf.kR36Step8 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C8 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C7, RcRSideALeaf.kR37Step8, RcRSideALeaf.kR36Step8, rcRblockSwapOpStep37_aux_C8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))))
  exact T.symm

/-- Move 9: far commutation of the swaps at depths 12 and 3. -/
private theorem rcRblockSwapOpStep37_aux_m9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C8 d M N P).hom ≫ (RcRSideALeaf.kR37Step9 d M N P).hom = (RcRSideALeaf.kR36Step9 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C9 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C8, RcRSideALeaf.kR37Step9, RcRSideALeaf.kR36Step9, rcRblockSwapOpStep37_aux_C9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (z)))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))))))
  exact T.symm

/-- Move 10: far commutation of the swaps at depths 12 and 2. -/
private theorem rcRblockSwapOpStep37_aux_m10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C9 d M N P).hom ≫ (RcRSideALeaf.kR37Step10 d M N P).hom = (RcRSideALeaf.kR36Step10 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C10 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C9, RcRSideALeaf.kR37Step10, RcRSideALeaf.kR36Step10, rcRblockSwapOpStep37_aux_C10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ (z))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))))))
  exact T.symm

/-- Move 11: far commutation of the swaps at depths 12 and 1. -/
private theorem rcRblockSwapOpStep37_aux_m11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C10 d M N P).hom ≫ (RcRSideALeaf.kR37Step11 d M N P).hom = (RcRSideALeaf.kR36Step11 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C11 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C10, RcRSideALeaf.kR37Step11, RcRSideALeaf.kR36Step11, rcRblockSwapOpStep37_aux_C11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))))))))
  exact T.symm

/-- Move 12: far commutation of the swaps at depths 12 and 8. -/
private theorem rcRblockSwapOpStep37_aux_m12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C11 d M N P).hom ≫ (RcRSideALeaf.kR37Step12 d M N P).hom = (RcRSideALeaf.kR36Step12 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C12 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C11, RcRSideALeaf.kR37Step12, RcRSideALeaf.kR36Step12, rcRblockSwapOpStep37_aux_C12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ (z))))))))) (sigma_far_comm ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))
  simp only [Iso.symm_hom] at T
  exact T.symm

/-- Move 13: far commutation of the swaps at depths 12 and 7. -/
private theorem rcRblockSwapOpStep37_aux_m13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C12 d M N P).hom ≫ (RcRSideALeaf.kR37Step13 d M N P).hom = (RcRSideALeaf.kR36Step13 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C13 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C12, RcRSideALeaf.kR37Step13, RcRSideALeaf.kR36Step13, rcRblockSwapOpStep37_aux_C13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ (z)))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))).symm)))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 14: far commutation of the swaps at depths 12 and 6. -/
private theorem rcRblockSwapOpStep37_aux_m14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C13 d M N P).hom ≫ (RcRSideALeaf.kR37Step14 d M N P).hom = (RcRSideALeaf.kR36Step14 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C14 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C13, RcRSideALeaf.kR37Step14, RcRSideALeaf.kR36Step14, rcRblockSwapOpStep37_aux_C14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((blockInterchange N (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ◁ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 15: far commutation of the swaps at depths 12 and 5. -/
private theorem rcRblockSwapOpStep37_aux_m15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C14 d M N P).hom ≫ (RcRSideALeaf.kR37Step15 d M N P).hom = (RcRSideALeaf.kR36Step15 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C15 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C14, RcRSideALeaf.kR37Step15, RcRSideALeaf.kR36Step15, rcRblockSwapOpStep37_aux_C15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ (z)))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ◁ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))))
  exact T.symm

/-- Move 16: far commutation of the swaps at depths 12 and 9. -/
private theorem rcRblockSwapOpStep37_aux_m16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C15 d M N P).hom ≫ (RcRSideALeaf.kR37Step16 d M N P).hom = (RcRSideALeaf.kR36Step16 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C16 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C15, RcRSideALeaf.kR37Step16, RcRSideALeaf.kR36Step16, rcRblockSwapOpStep37_aux_C16, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ◁ (z)))))))))) (sigma_far_comm ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))
  simp only [Iso.symm_hom] at T
  exact T.symm

/-- Move 17: far commutation of the swaps at depths 12 and 8. -/
private theorem rcRblockSwapOpStep37_aux_m17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C16 d M N P).hom ≫ (RcRSideALeaf.kR37Step17 d M N P).hom = (RcRSideALeaf.kR36Step17 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C17 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C16, RcRSideALeaf.kR37Step17, RcRSideALeaf.kR36Step17, rcRblockSwapOpStep37_aux_C17, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ◁ (z))))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A ((sinkBottomPast d.ev (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))).symm)))) ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))
  exact T.symm

/-- Move 18: far commutation of the swaps at depths 12 and 7. -/
private theorem rcRblockSwapOpStep37_aux_m18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C17 d M N P).hom ≫ (RcRSideALeaf.kR37Step18 d M N P).hom = (RcRSideALeaf.kR36Step18 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C18 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C17, RcRSideALeaf.kR37Step18, RcRSideALeaf.kR36Step18, rcRblockSwapOpStep37_aux_C18, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ◁ (z)))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((blockInterchange N (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ◁ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Move 19: far commutation of the swaps at depths 12 and 6. -/
private theorem rcRblockSwapOpStep37_aux_m19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C18 d M N P).hom ≫ (RcRSideALeaf.kR37Step19 d M N P).hom = (RcRSideALeaf.kR36Step19 d M N P).hom ≫ (rcRblockSwapOpStep37_aux_C19 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C18, RcRSideALeaf.kR37Step19, RcRSideALeaf.kR36Step19, rcRblockSwapOpStep37_aux_C19, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))))) ◁ (z))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ◁ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom)))))))
  exact T.symm

/-- Move 20: far commutation of the swaps at depths 12 and 7. -/
private theorem rcRblockSwapOpStep37_aux_m20 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37_aux_C19 d M N P).hom ≫ (RcRSideALeaf.kR37Step20 d M N P).hom = (RcRSideALeaf.kR36Step20 d M N P).hom ≫ (RcRSideALeaf.kR36Step21 d M N P).hom := by
  simp only [rcRblockSwapOpStep37_aux_C19, RcRSideALeaf.kR37Step20, RcRSideALeaf.kR36Step20, RcRSideALeaf.kR36Step21, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ◁ (z)))))))) (sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)))).symm))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))))) ◁ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange P ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom ▷ (d.coevDual) ≫ (α_ _ _ _).hom))))))
  exact T.symm

/-- Position 21 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e21 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step21 d M N P).hom = (RcRSideALeaf.kR36Step22 d M N P).hom := rfl

/-- Position 22 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step22 d M N P).hom = (RcRSideALeaf.kR36Step23 d M N P).hom := rfl

/-- Position 23 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e23 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step23 d M N P).hom = (RcRSideALeaf.kR36Step24 d M N P).hom := rfl

/-- Position 24 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e24 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step24 d M N P).hom = (RcRSideALeaf.kR36Step25 d M N P).hom := rfl

/-- Position 25 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e25 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step25 d M N P).hom = (RcRSideALeaf.kR36Step26 d M N P).hom := rfl

/-- Position 26 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e26 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step26 d M N P).hom = (RcRSideALeaf.kR36Step27 d M N P).hom := rfl

/-- Position 27 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step27 d M N P).hom = (RcRSideALeaf.kR36Step28 d M N P).hom := rfl

/-- Position 28 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step28 d M N P).hom = (RcRSideALeaf.kR36Step29 d M N P).hom := rfl

/-- Position 29 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e29 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step29 d M N P).hom = (RcRSideALeaf.kR36Step30 d M N P).hom := rfl

/-- Position 30 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e30 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step30 d M N P).hom = (RcRSideALeaf.kR36Step31 d M N P).hom := rfl

/-- Position 31 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e31 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step31 d M N P).hom = (RcRSideALeaf.kR36Step32 d M N P).hom := rfl

/-- Position 32 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep37_aux_e32 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR37Step32 d M N P).hom = (RcRSideALeaf.kR36Step33 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('C7', 'C1'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('C7', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('E6', 'P'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'C7'), ('Ed', 'E6'), ('C7', 'E6'), ('Ca', 'E6'), ('Ca', 'C7')], the side [('E6', 'P'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('C7', 'C1'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('C7', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'C7'), ('Ed', 'E6'), ('C7', 'E6'), ('Ca', 'E6'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep37 d M N P).hom ≫ (RcRSideALeaf.kR37C d M N P).hom = (RcRSideALeaf.kR36C d M N P).hom := by
  simp only [RcRSideALeaf.kR36C, RcRSideALeaf.kR37C, Iso.trans_hom]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m1 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m2 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m3 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m4 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m5 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m6 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m7 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m8 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m9 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m10 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m11 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m12 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m13 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m14 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m15 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m16 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m17 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m18 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m19 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep37_aux_m20 d M N P)]
  rw [rcRblockSwapOpStep37_aux_e21 d M N P, rcRblockSwapOpStep37_aux_e22 d M N P, rcRblockSwapOpStep37_aux_e23 d M N P, rcRblockSwapOpStep37_aux_e24 d M N P, rcRblockSwapOpStep37_aux_e25 d M N P, rcRblockSwapOpStep37_aux_e26 d M N P, rcRblockSwapOpStep37_aux_e27 d M N P, rcRblockSwapOpStep37_aux_e28 d M N P, rcRblockSwapOpStep37_aux_e29 d M N P, rcRblockSwapOpStep37_aux_e30 d M N P, rcRblockSwapOpStep37_aux_e31 d M N P, rcRblockSwapOpStep37_aux_e32 d M N P]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
