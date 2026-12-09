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
# rcrRES: the κ-square of the Σ step `rcl23PStep3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL36` (κ of the word before) and `kL37` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The step `rcl23PStep3` (`C2` past `Tn`, the brick `(tlComp₂₂ d.dual (sinkBottomPast d.coevDual d.T))` at depth 5) carried past the first move of both runs: the connecting cell on the words after `E8` passed `Ey`. -/
private noncomputable def rcl23PStep3_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL36Word1 d M N P ≅ RcrRES.kL37Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (sinkBottomPast d.coevDual d.T)) _ ≪≫ α_ _ _ _))))))

/-- Move 1: the step (depth 5) far-commutes with the first cell of both runs (Step 1: `E8` past `Ey`, both inserted at the top of the empty stacking (`srcEmptyPast`), depth 0). -/
private theorem rcl23PStep3_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep3 d M N P).hom ≫ (RcrRES.kL37Step1 d M N P).hom = (RcrRES.kL36Step1 d M N P).hom ≫ (rcl23PStep3_aux_C1 d M N P).hom := by
  unfold rcl23PStep3 kL37Step1 kL36Step1 rcl23PStep3_aux_C1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  exact (sigma_far_comm (srcEmptyPast d.evDual d.evDual) _).symm

/-- The carried step meets the side run's second cell `kL37Step2` (Step 2: `Tn` past `C2`: the same brick read back) and cancels. -/
private theorem rcl23PStep3_aux_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) {Z : unitObj B ⟶ unitObj B} (h : RcrRES.kL37Word2 d M N P ⟶ Z) :
    (rcl23PStep3_aux_C1 d M N P).hom ≫ (RcrRES.kL37Step2 d M N P).hom ≫ h = h := by
  have e : (kL37Step2 d M N P).hom = (rcl23PStep3_aux_C1 d M N P).inv := by
    unfold rcl23PStep3_aux_C1 kL37Step2
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc, tlComp₂₂_symm_hom]
  rw [e, Iso.hom_inv_id_assoc]

/-- Tail: the side run's `kL37Step3` is κ(w)'s `kL36Step2` (Step 2: `M` across `bp` (its strand braided)): the same cell on the same words (K texts identical modulo `kL37Aux`/`kL36Aux`). -/
private theorem rcl23PStep3_aux_t3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Step3 d M N P = RcrRES.kL36Step2 d M N P := rfl

/-- Tail: the side run's `kL37Step4` is κ(w)'s `kL36Step3` (Step 3: `M` past `C2`): the same cell on the same words (K texts identical modulo `kL37Aux`/`kL36Aux`). -/
private theorem rcl23PStep3_aux_t4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Step4 d M N P = RcrRES.kL36Step3 d M N P := rfl

/-- Tail: the side run's `kL37Step5` is κ(w)'s `kL36Step4` (Step 4: `TStar` past `P`): the same cell on the same words (K texts identical modulo `kL37Aux`/`kL36Aux`). -/
private theorem rcl23PStep3_aux_t5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Step5 d M N P = RcrRES.kL36Step4 d M N P := rfl

/-- Tail: the side run's `kL37Step6` is κ(w)'s `kL36Step5` (Step 5: `N` past `P`): the same cell on the same words (K texts identical modulo `kL37Aux`/`kL36Aux`). -/
private theorem rcl23PStep3_aux_t6 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kL37Step6 d M N P = RcrRES.kL36Step5 d M N P := rfl

/-- The Σ-sequences differ: κ(w) [('Ey', 'E8'), ('C2', 'M'), ('P', 'TStar'), ('P', 'N')], the side [('Tn', 'C2'), ('Ey', 'E8'), ('C2', 'Tn'), ('C2', 'M'), ('P', 'TStar'), ('P', 'N')]. -/
@[reassoc]
theorem kapSq_rcl23PStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcl23PStep3 d M N P).hom ≫ (RcrRES.kL37C d M N P).hom = (RcrRES.kL36C d M N P).hom := by
  -- SEQ-DIFF (CANCEL): the side run κ(w′) = [`E8` past `Ey`, the step's own brick read back (`kL37Step2`), then κ(w)'s cells 2..5];
  -- the step is carried past the first cell by far commutation (`rcl23PStep3_aux_m1`), cancels against `kL37Step2` (`rcl23PStep3_aux_cancel`), and the tails
  -- coincide cell by cell (`rcl23PStep3_aux_t<j>`, `rfl`).
  simp only [kL36C, kL37C, Iso.trans_hom]
  rw [reassoc_of% (rcl23PStep3_aux_m1 d M N P), rcl23PStep3_aux_cancel d M N P, rcl23PStep3_aux_t3 d M N P, rcl23PStep3_aux_t4 d M N P, rcl23PStep3_aux_t5 d M N P, rcl23PStep3_aux_t6 d M N P]


end

end RcrRES

end TwoDualizableData

end Cattrace
