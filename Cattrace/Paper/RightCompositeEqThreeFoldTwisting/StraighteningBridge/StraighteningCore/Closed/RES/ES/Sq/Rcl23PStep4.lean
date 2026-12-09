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
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares

/-!
# rcrRES: the κ-square of the Σ step `rcl23PStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL37` (κ of the word before) and `kL38` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The word `kL37Word1` after `M` crossed `bp` (the side run's second move taken before `C2` passed `Tn`): an intermediate word of the reordering. -/
private abbrev rcl23PStep4_aux_W1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- The word `kL37Word3` after `TStar` passed `P` (before `M` passed `C2`): an intermediate word of the reordering. -/
private abbrev rcl23PStep4_aux_W2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.TStar))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.T))) ≫ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫ (𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A) ≫ (braid A d.dual) ≫ d.ev

/-- The step `rcl23PStep4` (`C2` past `N`, depth 4) carried past `E8` past `Ey`. -/
private noncomputable def rcl23PStep4_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Word1 d M N P ≅ RcrRES.kL38Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)) _ ≪≫ α_ _ _ _)))))

/-- `M` across `bp` (the side run's second move, `kL38Aux1`) on the word before `C2` passed `N`. -/
private noncomputable def rcl23PStep4_aux_D2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Word1 d M N P ≅ rcl23PStep4_aux_W1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((kL38Aux1 d M N P).symm) _ ≪≫ α_ _ _ _))))))))

/-- The step carried past `M` across `bp`. -/
private noncomputable def rcl23PStep4_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl23PStep4_aux_W1 d M N P ≅ RcrRES.kL38Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)) _ ≪≫ α_ _ _ _)))))

/-- `TStar` past `P` (the side run's third move) on the intermediate word; its target is the side run's `kL38Word4`. -/
private noncomputable def rcl23PStep4_aux_D3 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl23PStep4_aux_W1 d M N P ≅ RcrRES.kL38Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ d.TStar)).symm)) _ ≪≫ α_ _ _ _)))

/-- The step carried past `TStar` past `P`: it now sits where the side run reads it back (`kL38Step4`). -/
private noncomputable def rcl23PStep4_aux_C3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL38Word4 d M N P ≅ RcrRES.kL38Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)) _ ≪≫ α_ _ _ _)))))

/-- `C2` past `Tn` (the side run's sixth move) taken before `N` past `P`. -/
private noncomputable def rcl23PStep4_aux_E1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL38Word4 d M N P ≅ rcl23PStep4_aux_W2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual d.T).symm)) _ ≪≫ α_ _ _ _))))))

/-- `N` past `P` after `C2` past `Tn`. -/
private noncomputable def rcl23PStep4_aux_F1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl23PStep4_aux_W2 d M N P ≅ RcrRES.kL38Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ N)).symm)) _ ≪≫ α_ _ _ _))))

/-- `C2` past `Tn` taken before `TStar` past `P`; its target is κ(w)'s `kL37Word3`. -/
private noncomputable def rcl23PStep4_aux_E2 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl23PStep4_aux_W1 d M N P ≅ RcrRES.kL37Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual d.T).symm)) _ ≪≫ α_ _ _ _))))))

/-- `TStar` past `P` on κ(w)'s `kL37Word3` (before `M` past `C2`). -/
private noncomputable def rcl23PStep4_aux_F2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Word3 d M N P ≅ rcl23PStep4_aux_W2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ d.TStar)).symm)) _ ≪≫ α_ _ _ _)))

/-- `M` past `C2` after `TStar` past `P`; its target is κ(w)'s `kL37Word5`. -/
private noncomputable def rcl23PStep4_aux_G1 (d : TwoDualizableData A) (M N P : A ⟶ A) : rcl23PStep4_aux_W2 d M N P ≅ RcrRES.kL37Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual M).symm)) _ ≪≫ α_ _ _ _)))))))

/-- The side run's auxiliary cell is κ(w)'s (the same signature and body in K). -/
private theorem rcl23PStep4_aux_eA (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL38Aux1 d M N P = RcrRES.kL37Aux1 d M N P := rfl

/-- Move 1: the step (depth 4) far-commutes with `E8` past `Ey` (depth 0). -/
private theorem rcl23PStep4_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4 d M N P).hom ≫ (RcrRES.kL38Step1 d M N P).hom = (RcrRES.kL37Step1 d M N P).hom ≫ (rcl23PStep4_aux_C1 d M N P).hom := by
  unfold rcl23PStep4 kL38Step1 kL37Step1 rcl23PStep4_aux_C1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact (sigma_far_comm (srcEmptyPast d.evDual d.evDual) _).symm

/-- Move 2: the carried step (depth 4) far-commutes with `M` across `bp` (depth 7). -/
private theorem rcl23PStep4_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4_aux_C1 d M N P).hom ≫ (RcrRES.kL38Step2 d M N P).hom = (rcl23PStep4_aux_D2 d M N P).hom ≫ (rcl23PStep4_aux_C2 d M N P).hom := by
  unfold rcl23PStep4_aux_C1 kL38Step2 rcl23PStep4_aux_D2 rcl23PStep4_aux_C2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 4 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual (sinkBottomPast d.coevDual N)) _

/-- Move 3: the carried step (depth 4) far-commutes with `TStar` past `P` (depth 2). -/
private theorem rcl23PStep4_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4_aux_C2 d M N P).hom ≫ (RcrRES.kL38Step3 d M N P).hom = (rcl23PStep4_aux_D3 d M N P).hom ≫ (rcl23PStep4_aux_C3 d M N P).hom := by
  unfold rcl23PStep4_aux_C2 kL38Step3 rcl23PStep4_aux_D3 rcl23PStep4_aux_C3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 2 (refine congrArg (whiskerLeft _) ?_)
  exact (sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ d.TStar)).symm)) _).symm

/-- The carried step meets the side run's `kL38Step4` (`N` past `C2`: the same brick read back) and cancels. -/
private theorem rcl23PStep4_aux_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) {Z : unitObj B ⟶ unitObj B} (h : RcrRES.kL38Word4 d M N P ⟶ Z) :
    (rcl23PStep4_aux_C3 d M N P).hom ≫ (RcrRES.kL38Step4 d M N P).hom ≫ h = h := by
  have e : (kL38Step4 d M N P).hom = (rcl23PStep4_aux_C3 d M N P).inv := by
    unfold rcl23PStep4_aux_C3 kL38Step4
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc, tlComp₂₂_symm_hom]
  rw [e, Iso.hom_inv_id_assoc]

/-- Reorder 1: `N` past `P` (depth 3) and `C2` past `Tn` (depth 5) far-commute. -/
private theorem rcl23PStep4_aux_r1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (RcrRES.kL38Step5 d M N P).hom ≫ (RcrRES.kL38Step6 d M N P).hom = (rcl23PStep4_aux_E1 d M N P).hom ≫ (rcl23PStep4_aux_F1 d M N P).hom := by
  unfold kL38Step5 kL38Step6 rcl23PStep4_aux_E1 rcl23PStep4_aux_F1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ N)).symm)) _

/-- Reorder 2: `TStar` past `P` (depth 2) and `C2` past `Tn` (depth 5) far-commute. -/
private theorem rcl23PStep4_aux_r2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4_aux_D3 d M N P).hom ≫ (rcl23PStep4_aux_E1 d M N P).hom = (rcl23PStep4_aux_E2 d M N P).hom ≫ (rcl23PStep4_aux_F2 d M N P).hom := by
  unfold rcl23PStep4_aux_D3 rcl23PStep4_aux_E1 rcl23PStep4_aux_E2 rcl23PStep4_aux_F2
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 2 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ d.TStar)).symm)) _

/-- Reorder 3: `M` across `bp` (depth 7) and `C2` past `Tn` (depth 5) far-commute; the result is κ(w)'s cells 2 and 3. -/
private theorem rcl23PStep4_aux_r3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4_aux_D2 d M N P).hom ≫ (rcl23PStep4_aux_E2 d M N P).hom = (RcrRES.kL37Step2 d M N P).hom ≫ (RcrRES.kL37Step3 d M N P).hom := by
  unfold rcl23PStep4_aux_D2 rcl23PStep4_aux_E2 kL37Step2 kL37Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  rw [rcl23PStep4_aux_eA d M N P]
  iterate 5 (refine congrArg (whiskerLeft _) ?_)
  exact (sigma_far_comm (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual d.T).symm)) _).symm

/-- Reorder 4: `N` past `P` (depth 3) and `M` past `C2` (depth 6) far-commute; the result ends with κ(w)'s `kL37Step6`. -/
private theorem rcl23PStep4_aux_r4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4_aux_F1 d M N P).hom ≫ (RcrRES.kL38Step7 d M N P).hom = (rcl23PStep4_aux_G1 d M N P).hom ≫ (RcrRES.kL37Step6 d M N P).hom := by
  unfold rcl23PStep4_aux_F1 kL38Step7 rcl23PStep4_aux_G1 kL37Step6
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ N)).symm)) _

/-- Reorder 5: `TStar` past `P` (depth 2) and `M` past `C2` (depth 6) far-commute; the result is κ(w)'s cells 4 and 5. -/
private theorem rcl23PStep4_aux_r5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4_aux_F2 d M N P).hom ≫ (rcl23PStep4_aux_G1 d M N P).hom = (RcrRES.kL37Step4 d M N P).hom ≫ (RcrRES.kL37Step5 d M N P).hom := by
  unfold rcl23PStep4_aux_F2 rcl23PStep4_aux_G1 kL37Step4 kL37Step5
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 2 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ d.dual ((blockInterchange P (𝟙 d.dual ⊗ₘ d.TStar)).symm)) _

/-- The Σ-sequences differ: κ(w) [('Ey', 'E8'), ('C2', 'Tn'), ('C2', 'M'), ('P', 'TStar'), ('P', 'N')], the side [('N', 'C2'), ('Ey', 'E8'), ('P', 'TStar'), ('C2', 'N'), ('P', 'N'), ('C2', 'Tn'), ('C2', 'M')]. -/
@[reassoc]
theorem kapSq_rcl23PStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep4 d M N P).hom ≫ (RcrRES.kL38C d M N P).hom = (RcrRES.kL37C d M N P).hom := by
  -- SEQ-DIFF (carry + CANCEL + REORDER): the side run κ(w′) = [E8Ey, Mbp, TStarP, the step read back, NP, TnC2, MC2] against κ(w) =
  -- [E8Ey, TnC2, Mbp, MC2, TStarP, NP]. The step is carried through the first three cells by far commutation (`m1`–`m3`), cancels against
  -- `kL38Step4` (`cancel`), and the remaining five cells are reordered into κ(w)'s by five far commutations (`r1`–`r5`), every
  -- intermediate cell spelled on its word (`W1`, `W2` the two words not in K).
  simp only [kL37C, kL38C, Iso.trans_hom]
  rw [reassoc_of% (rcl23PStep4_aux_m1 d M N P), reassoc_of% (rcl23PStep4_aux_m2 d M N P), reassoc_of% (rcl23PStep4_aux_m3 d M N P), rcl23PStep4_aux_cancel d M N P, reassoc_of% (rcl23PStep4_aux_r1 d M N P), reassoc_of% (rcl23PStep4_aux_r2 d M N P), reassoc_of% (rcl23PStep4_aux_r3 d M N P), rcl23PStep4_aux_r4 d M N P, reassoc_of% (rcl23PStep4_aux_r5 d M N P)]


end

end RcrRES

end TwoDualizableData

end Cattrace
