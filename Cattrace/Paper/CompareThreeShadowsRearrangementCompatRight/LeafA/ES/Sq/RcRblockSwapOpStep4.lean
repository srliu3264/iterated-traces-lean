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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaHexagonSrcTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR3` (κ of the word before) and `kR4` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [rcRblockSwapOpStep4] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 17 elementary moves (15 far commutations, 2 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word1 d M N P ≅ RcRSideALeaf.kR4Word1 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word2 d M N P ≅ RcRSideALeaf.kR4Word2 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word3 d M N P ≅ RcRSideALeaf.kR4Word3 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word4 d M N P ≅ RcRSideALeaf.kR4Word4 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word5 d M N P ≅ RcRSideALeaf.kR4Word5 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word6 d M N P ≅ RcRSideALeaf.kR4Word6 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top of the empty stacking (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word7 d M N P ≅ RcRSideALeaf.kR4Word7 d M N P :=
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcEmptyPast d.coev d.evDual) _ ≪≫ α_ _ _ _)

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word9 d M N P ≅ RcRSideALeaf.kR4Word9 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word10 d M N P ≅ RcRSideALeaf.kR4Word10 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word11 d M N P ≅ RcRSideALeaf.kR4Word11 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C11 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word12 d M N P ≅ RcRSideALeaf.kR4Word12 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word13 d M N P ≅ RcRSideALeaf.kR4Word13 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word14 d M N P ≅ RcRSideALeaf.kR4Word14 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word15 d M N P ≅ RcRSideALeaf.kR4Word15 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word16 d M N P ≅ RcRSideALeaf.kR4Word16 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- A cell of the connecting run (`Ey` past `C1`, both inserted at the top above `ccA*` (`srcEmptyPast`)). -/
noncomputable def rcRblockSwapOpStep4_aux_C16 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR3Word17 d M N P ≅ RcRSideALeaf.kR4Word17 d M N P :=
  whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) _ ≪≫ α_ _ _ _))

/-- The side run's bookkeeping cell `kR4Aux1` is κ(w)'s `kR3Aux1` (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_eA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR4Aux1 d M N P = RcRSideALeaf.kR3Aux1 d M N P := rfl

/-- Move 1: far commutation of the swaps at depths 0 and 8. -/
private theorem rcRblockSwapOpStep4_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4 d M N P).hom ≫ (RcRSideALeaf.kR4Step1 d M N P).hom = (RcRSideALeaf.kR3Step1 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C1 d M N P).hom := by
  simp only [rcRblockSwapOpStep4, RcRSideALeaf.kR4Step1, RcRSideALeaf.kR3Step1, rcRblockSwapOpStep4_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ◁ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))
  exact T

/-- Move 2: far commutation of the swaps at depths 0 and 7. -/
private theorem rcRblockSwapOpStep4_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C1 d M N P).hom ≫ (RcRSideALeaf.kR4Step2 d M N P).hom = (RcRSideALeaf.kR3Step2 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C2 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C1, RcRSideALeaf.kR4Step2, RcRSideALeaf.kR3Step2, rcRblockSwapOpStep4_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ◁ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom))))))))
  exact T

/-- Move 3: far commutation of the swaps at depths 0 and 6. -/
private theorem rcRblockSwapOpStep4_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C2 d M N P).hom ≫ (RcRSideALeaf.kR4Step3 d M N P).hom = (RcRSideALeaf.kR3Step3 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C3 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C2, RcRSideALeaf.kR4Step3, RcRSideALeaf.kR3Step3, rcRblockSwapOpStep4_aux_C3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ◁ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ◁ ((braid d.dual A) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom)))))))
  exact T

/-- Move 4: far commutation of the swaps at depths 0 and 5. -/
private theorem rcRblockSwapOpStep4_aux_m4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C3 d M N P).hom ≫ (RcRSideALeaf.kR4Step4 d M N P).hom = (RcRSideALeaf.kR3Step4 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C4 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C3, RcRSideALeaf.kR4Step4, RcRSideALeaf.kR3Step4, rcRblockSwapOpStep4_aux_C4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ◁ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (braid d.dual A)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))) ≫ (α_ _ _ _).hom))))))
  exact T

/-- Move 5: far commutation of the swaps at depths 0 and 4. -/
private theorem rcRblockSwapOpStep4_aux_m5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C4 d M N P).hom ≫ (RcRSideALeaf.kR4Step5 d M N P).hom = (RcRSideALeaf.kR3Step5 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C5 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C4, RcRSideALeaf.kR4Step5, RcRSideALeaf.kR3Step5, rcRblockSwapOpStep4_aux_C5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))))
  exact T

/-- Move 6: far commutation of the swaps at depths 0 and 3. -/
private theorem rcRblockSwapOpStep4_aux_m6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C5 d M N P).hom ≫ (RcRSideALeaf.kR4Step6 d M N P).hom = (RcRSideALeaf.kR3Step6 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C6 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C5, RcRSideALeaf.kR4Step6, RcRSideALeaf.kR3Step6, rcRblockSwapOpStep4_aux_C6, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom))))
  exact T

/-- Move 7: far commutation of the swaps at depths 0 and 2. -/
private theorem rcRblockSwapOpStep4_aux_m7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C6 d M N P).hom ≫ (RcRSideALeaf.kR4Step7 d M N P).hom = (RcRSideALeaf.kR3Step7 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C7 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C6, RcRSideALeaf.kR4Step7, RcRSideALeaf.kR3Step7, rcRblockSwapOpStep4_aux_C7, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.coev d.evDual) (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))))) ≫ (α_ _ _ _).hom)))
  exact T

/-- Move 8: the hexagon of the three events at depths 0..2: the kit row `sigma_hexagon_src_top` letter for letter. -/
private theorem rcRblockSwapOpStep4_aux_m8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR3Step8 d M N P).hom ≫ (RcRSideALeaf.kR3Step9 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C8 d M N P).hom = (rcRblockSwapOpStep4_aux_C7 d M N P).hom ≫ (RcRSideALeaf.kR4Step8 d M N P).hom ≫ (RcRSideALeaf.kR4Step9 d M N P).hom := by
  have H := sigma_hexagon_src_top d.coev d.evDual d.coev ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))))))
  simp only [rcRblockSwapOpStep4_aux_C7, RcRSideALeaf.kR4Step8, RcRSideALeaf.kR4Step9, RcRSideALeaf.kR3Step8, RcRSideALeaf.kR3Step9, rcRblockSwapOpStep4_aux_C8, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [Category.assoc]
  exact (congrArg (fun z => z) H).symm

/-- Move 9: far commutation of the swaps at depths 1 and 10. -/
private theorem rcRblockSwapOpStep4_aux_m9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C8 d M N P).hom ≫ (RcRSideALeaf.kR4Step10 d M N P).hom = (RcRSideALeaf.kR3Step10 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C9 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C8, RcRSideALeaf.kR4Step10, RcRSideALeaf.kR3Step10, rcRblockSwapOpStep4_aux_C9, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))) ≫ (α_ _ _ _).hom))))))))))
  exact T

/-- Move 10: far commutation of the swaps at depths 1 and 9. -/
private theorem rcRblockSwapOpStep4_aux_m10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C9 d M N P).hom ≫ (RcRSideALeaf.kR4Step11 d M N P).hom = (RcRSideALeaf.kR3Step11 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C10 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C9, RcRSideALeaf.kR4Step11, RcRSideALeaf.kR3Step11, rcRblockSwapOpStep4_aux_C10, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))) ≫ (α_ _ _ _).hom)))))))))
  exact T

/-- Move 11: far commutation of the swaps at depths 1 and 8. -/
private theorem rcRblockSwapOpStep4_aux_m11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C10 d M N P).hom ≫ (RcRSideALeaf.kR4Step12 d M N P).hom = (RcRSideALeaf.kR3Step12 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C11 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C10, RcRSideALeaf.kR4Step12, RcRSideALeaf.kR3Step12, rcRblockSwapOpStep4_aux_C11, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))))))
  exact T

/-- Move 12: far commutation of the swaps at depths 1 and 7. -/
private theorem rcRblockSwapOpStep4_aux_m12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C11 d M N P).hom ≫ (RcRSideALeaf.kR4Step13 d M N P).hom = (RcRSideALeaf.kR3Step13 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C12 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C11, RcRSideALeaf.kR4Step13, RcRSideALeaf.kR3Step13, rcRblockSwapOpStep4_aux_C12, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))) ≫ (α_ _ _ _).hom)))))))
  exact T

/-- Move 13: far commutation of the swaps at depths 1 and 6. -/
private theorem rcRblockSwapOpStep4_aux_m13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C12 d M N P).hom ≫ (RcRSideALeaf.kR4Step14 d M N P).hom = (RcRSideALeaf.kR3Step14 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C13 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C12, RcRSideALeaf.kR4Step14, RcRSideALeaf.kR3Step14, rcRblockSwapOpStep4_aux_C13, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (braid d.dual A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))) ≫ (α_ _ _ _).hom))))))
  exact T

/-- Move 14: far commutation of the swaps at depths 1 and 5. -/
private theorem rcRblockSwapOpStep4_aux_m14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C13 d M N P).hom ≫ (RcRSideALeaf.kR4Step15 d M N P).hom = (RcRSideALeaf.kR3Step15 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C14 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C13, RcRSideALeaf.kR4Step15, RcRSideALeaf.kR3Step15, rcRblockSwapOpStep4_aux_C14, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))) ≫ (α_ _ _ _).hom)))))
  exact T

/-- Move 15: far commutation of the swaps at depths 1 and 4. -/
private theorem rcRblockSwapOpStep4_aux_m15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C14 d M N P).hom ≫ (RcRSideALeaf.kR4Step16 d M N P).hom = (RcRSideALeaf.kR3Step16 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C15 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C14, RcRSideALeaf.kR4Step16, RcRSideALeaf.kR3Step16, rcRblockSwapOpStep4_aux_C15, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom))))
  exact T

/-- Move 16: far commutation of the swaps at depths 1 and 3. -/
private theorem rcRblockSwapOpStep4_aux_m16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4_aux_C15 d M N P).hom ≫ (RcRSideALeaf.kR4Step17 d M N P).hom = (RcRSideALeaf.kR3Step17 d M N P).hom ≫ (rcRblockSwapOpStep4_aux_C16 d M N P).hom := by
  simp only [rcRblockSwapOpStep4_aux_C15, RcRSideALeaf.kR4Step17, RcRSideALeaf.kR3Step17, rcRblockSwapOpStep4_aux_C16, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ (z)) (sigma_far_comm (tlComp₂₂ A (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm)) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))) ≫ (α_ _ _ _).hom)))
  exact T

/-- Move 17: the hexagon of the three events at depths 1..3 (carrier m: srcBottomPast d.evDual, forward reading). -/
private theorem rcRblockSwapOpStep4_aux_m17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcRSideALeaf.kR3Step18 d M N P).hom ≫ (RcRSideALeaf.kR3Step19 d M N P).hom ≫ (RcRSideALeaf.kR3Step20 d M N P).hom = (rcRblockSwapOpStep4_aux_C16 d M N P).hom ≫ (RcRSideALeaf.kR4Step18 d M N P).hom ≫ (RcRSideALeaf.kR4Step19 d M N P).hom := by
  have H := swap_rest_of (tlComp_lift_swap A (srcBottomPast_swap d.evDual (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv d.dual) (tlComp₂₂ d.dual (srcEmptyPast d.coev d.evDual)) ≪≫ (α_ _ _ _).symm))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual)))))))))))
  simp only [rcRblockSwapOpStep4_aux_C16, RcRSideALeaf.kR4Step18, RcRSideALeaf.kR4Step19, RcRSideALeaf.kR3Step18, RcRSideALeaf.kR3Step19, RcRSideALeaf.kR3Step20, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  exact (congrArg (fun z => d.coev ◁ (z)) H).symm

/-- Position 20 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e20 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step20 d M N P).hom = (RcRSideALeaf.kR3Step21 d M N P).hom := rfl

/-- Position 21 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e21 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step21 d M N P).hom = (RcRSideALeaf.kR3Step22 d M N P).hom := rfl

/-- Position 22 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e22 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step22 d M N P).hom = (RcRSideALeaf.kR3Step23 d M N P).hom := rfl

/-- Position 23 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e23 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step23 d M N P).hom = (RcRSideALeaf.kR3Step24 d M N P).hom := rfl

/-- Position 24 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e24 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step24 d M N P).hom = (RcRSideALeaf.kR3Step25 d M N P).hom := rfl

/-- Position 25 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e25 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step25 d M N P).hom = (RcRSideALeaf.kR3Step26 d M N P).hom := rfl

/-- Position 26 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e26 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step26 d M N P).hom = (RcRSideALeaf.kR3Step27 d M N P).hom := rfl

/-- Position 27 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e27 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step27 d M N P).hom = (RcRSideALeaf.kR3Step28 d M N P).hom := rfl

/-- Position 28 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e28 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step28 d M N P).hom = (RcRSideALeaf.kR3Step29 d M N P).hom := rfl

/-- Position 29 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcRblockSwapOpStep4_aux_e29 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcRSideALeaf.kR4Step29 d M N P).hom = (RcRSideALeaf.kR3Step30 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('M', 'Cc'), ('Ey', 'Cc'), ('C1', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('E6', 'E8'), ('M', 'E8'), ('Ey', 'E8'), ('C1', 'E8'), ('C1', 'Ey'), ('Ca', 'N'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'C7'), ('E6', 'Eb'), ('E6', 'N'), ('E6', 'P'), ('Ca', 'C7')], the side [('C1', 'Ey'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('E6', 'Cc'), ('M', 'Cc'), ('C1', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('E6', 'E8'), ('M', 'E8'), ('C1', 'E8'), ('Ey', 'E8'), ('Ca', 'N'), ('C7', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'C7'), ('E6', 'Eb'), ('E6', 'N'), ('E6', 'P'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep4 d M N P).hom ≫ (RcRSideALeaf.kR4C d M N P).hom = (RcRSideALeaf.kR3C d M N P).hom := by
  simp only [RcRSideALeaf.kR3C, RcRSideALeaf.kR4C, Iso.trans_hom]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m1 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m2 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m3 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m4 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m5 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m6 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m7 d M N P)]
  rw [← reassoc_of% (rcRblockSwapOpStep4_aux_m8 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m9 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m10 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m11 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m12 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m13 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m14 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m15 d M N P)]
  rw [reassoc_of% (rcRblockSwapOpStep4_aux_m16 d M N P)]
  rw [← reassoc_of% (rcRblockSwapOpStep4_aux_m17 d M N P)]
  rw [rcRblockSwapOpStep4_aux_e20 d M N P, rcRblockSwapOpStep4_aux_e21 d M N P, rcRblockSwapOpStep4_aux_e22 d M N P, rcRblockSwapOpStep4_aux_e23 d M N P, rcRblockSwapOpStep4_aux_e24 d M N P, rcRblockSwapOpStep4_aux_e25 d M N P, rcRblockSwapOpStep4_aux_e26 d M N P, rcRblockSwapOpStep4_aux_e27 d M N P, rcRblockSwapOpStep4_aux_e28 d M N P, rcRblockSwapOpStep4_aux_e29 d M N P]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
