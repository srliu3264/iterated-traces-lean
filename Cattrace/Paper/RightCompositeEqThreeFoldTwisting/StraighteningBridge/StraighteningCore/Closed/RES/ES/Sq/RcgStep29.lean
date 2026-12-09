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

/-!
# rcrRES: the κ-square of the Σ step `rcgStep29` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR50` (κ of the word before) and `kR51` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- The step's swap (`P` past `Ca`, the brick of `rcgStep29`) carried past the first κ cell, on the word after the carry of `C2`. -/
private noncomputable def rcgStep29_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR50Word1 d M N P ≅ RcrRES.kR51Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) _ ≪≫ α_ _ _ _))))))))))

/-- The side run's bookkeeping cell of its step 1 is κ(w)'s (identical texts). -/
private theorem rcgStep29_aux_eA1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR51Aux1 d M N P = RcrRES.kR50Aux1 d M N P := rfl

/-- Far move 1: the step's swap (letters 10-11) past the carry of `C2` after `b` (letters 13-14): `sigma_far_comm`. -/
private theorem rcgStep29_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep29 d M N P).hom ≫ (RcrRES.kR51Step1 d M N P).hom =
      (RcrRES.kR50Step1 d M N P).hom ≫ (rcgStep29_aux_C1 d M N P).hom := by
  unfold rcgStep29 RcrRES.kR51Step1 RcrRES.kR50Step1 rcgStep29_aux_C1
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  rw [rcgStep29_aux_eA1]
  iterate 9 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) _

/-- Far move 2: the carried swap past `E6` past `C2` (the last two letters, no rest): `sigma_far_comm`; it meets κ(w)'s own cell
`kR50Step3`. -/
private theorem rcgStep29_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep29_aux_C1 d M N P).hom ≫ (RcrRES.kR51Step2 d M N P).hom =
      (RcrRES.kR50Step2 d M N P).hom ≫ (RcrRES.kR50Step3 d M N P).hom := by
  unfold rcgStep29_aux_C1 RcrRES.kR51Step2 RcrRES.kR50Step2 RcrRES.kR50Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 9 (refine congrArg (whiskerLeft _) ?_)
  exact sigma_far_comm (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) _

/-- Tail: the side run's step 3 is κ(w)'s step 4 (identical texts, the words equal). -/
private theorem rcgStep29_aux_t3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR51Step3 d M N P = RcrRES.kR50Step4 d M N P := rfl

/-- Tail: the side run's step 4 is κ(w)'s step 5 (identical texts, the words equal). -/
private theorem rcgStep29_aux_t4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR51Step4 d M N P = RcrRES.kR50Step5 d M N P := rfl

/-- Tail: the side run's step 5 is κ(w)'s step 6 (identical texts, the words equal). -/
private theorem rcgStep29_aux_t5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR51Step5 d M N P = RcrRES.kR50Step6 d M N P := rfl

/-- Tail: the side run's step 6 is κ(w)'s step 7 (identical texts, the words equal). -/
private theorem rcgStep29_aux_t6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR51Step6 d M N P = RcrRES.kR50Step7 d M N P := rfl

/-- Tail: the side run's step 7 is κ(w)'s step 8 (identical texts, the words equal). -/
private theorem rcgStep29_aux_t7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR51Step7 d M N P = RcrRES.kR50Step8 d M N P := rfl

/-- The Σ-sequences differ: κ(w) [('C2', 'E6'), ('Ca', 'P'), ('Ed', 'E6')], the side [('Ca', 'P'), ('C2', 'E6'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep29 d M N P).hom ≫ (RcrRES.kR51C d M N P).hom = (RcrRES.kR50C d M N P).hom := by
  simp only [RcrRES.kR50C, RcrRES.kR51C, Iso.trans_hom]
  rw [reassoc_of% (rcgStep29_aux_m1 d M N P), reassoc_of% (rcgStep29_aux_m2 d M N P), rcgStep29_aux_t3 d M N P,
    rcgStep29_aux_t4 d M N P, rcgStep29_aux_t5 d M N P, rcgStep29_aux_t6 d M N P, rcgStep29_aux_t7 d M N P]


end

end RcrRES

end TwoDualizableData

end Cattrace
