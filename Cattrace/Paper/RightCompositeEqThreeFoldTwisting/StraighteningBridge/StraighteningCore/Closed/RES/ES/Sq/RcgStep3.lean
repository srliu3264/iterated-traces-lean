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
# rcrRES: the κ-square of the Σ step `rcgStep3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR24` (κ of the word before) and `kR25` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (`Eb`, `Cc`) at the intermediate words of κ(w) = `kR24`, each a 2-cell `kR24Word_j ⟶ kR25Word_j`; after κ(w)'s steps on the letters before it, it is κ(w)'s own step `kR24Step4`; the tails coincide cell by cell (`rfl`). -/

/-- The carried swap (`Eb`, `Cc`) at `kR24Word1`. -/
private noncomputable def rcgStep3_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR24Word1 d M N P ⟶ RcrRES.kR25Word1 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))

/-- The carried swap (`Eb`, `Cc`) at `kR24Word2`. -/
private noncomputable def rcgStep3_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR24Word2 d M N P ⟶ RcrRES.kR25Word2 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.coevDual) ≫ runit A)) ≫ (d.ev))))))))) ≫ (α_ _ _ _).hom)))

/-- The carried swap (`Eb`, `Cc`) at `kR24Word3`. -/
private noncomputable def rcgStep3_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR24Word3 d M N P ⟶ RcrRES.kR25Word3 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ (((α_ _ _ _).inv ≫ (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (d.coevDual))))))))) ≫ (α_ _ _ _).hom)))

/-- The Σ-sequences differ: κ(w) [('C2', 'M'), ('C2', 'E6'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')], the side [('Eb', 'Cc'), ('C2', 'M'), ('C2', 'E6'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep3 d M N P).hom ≫ (RcrRES.kR25C d M N P).hom = (RcrRES.kR24C d M N P).hom := by
  have eA1 : RcrRES.kR25Aux1 d M N P = RcrRES.kR24Aux1 d M N P := rfl
  have eA2 : RcrRES.kR25Aux2 d M N P = RcrRES.kR24Aux2 d M N P := rfl
  have far1 : (rcgStep3 d M N P).hom ≫ (RcrRES.kR25Step1 d M N P).hom = (RcrRES.kR24Step1 d M N P).hom ≫ rcgStep3_aux_S1 d M N P := by
    simp only [rcgStep3, rcgStep3_aux_S1, RcrRES.kR24Step1, RcrRES.kR25Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange M ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)).hom ▷ ((braid A d.dual) ≫ (d.ev)) ≫ (α_ _ _ _).hom))))))))
    exact T
  have far2 : rcgStep3_aux_S1 d M N P ≫ (RcrRES.kR25Step2 d M N P).hom = (RcrRES.kR24Step2 d M N P).hom ≫ rcgStep3_aux_S2 d M N P := by
    simp only [rcgStep3_aux_S1, rcgStep3_aux_S2, RcrRES.kR24Step2, RcrRES.kR25Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [eA1]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ◁ (((α_ _ _ _).inv ≫ (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR24Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm).hom ▷ (d.ev) ≫ (α_ _ _ _).hom)))))))))
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at T
    exact T
  have far3 : rcgStep3_aux_S2 d M N P ≫ (RcrRES.kR25Step3 d M N P).hom = (RcrRES.kR24Step3 d M N P).hom ≫ rcgStep3_aux_S3 d M N P := by
    simp only [rcgStep3_aux_S2, rcgStep3_aux_S3, RcrRES.kR24Step3, RcrRES.kR25Step3, whiskerLeftIso_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ◁ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ◁ ((sinkTopEmptyPast d.ev d.coevDual).hom)))))))))
    exact T
  have merge : rcgStep3_aux_S3 d M N P = (RcrRES.kR24Step4 d M N P).hom := by
    simp only [rcgStep3_aux_S3, RcrRES.kR24Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have e4 : (RcrRES.kR25Step4 d M N P).hom = (RcrRES.kR24Step5 d M N P).hom := rfl
  have e5 : (RcrRES.kR25Step5 d M N P).hom = (RcrRES.kR24Step6 d M N P).hom := rfl
  have e6 : (RcrRES.kR25Step6 d M N P).hom = (RcrRES.kR24Step7 d M N P).hom := rfl
  have e7 : (RcrRES.kR25Step7 d M N P).hom = (RcrRES.kR24Step8 d M N P).hom := rfl
  have e8 : (RcrRES.kR25Step8 d M N P).hom = (RcrRES.kR24Step9 d M N P).hom := rfl
  have e9 : (RcrRES.kR25Step9 d M N P).hom = (RcrRES.kR24Step10 d M N P).hom := rfl
  have e10 : (RcrRES.kR25Step10 d M N P).hom = (RcrRES.kR24Step11 d M N P).hom := rfl
  have e11 : (RcrRES.kR25Step11 d M N P).hom = (RcrRES.kR24Step12 d M N P).hom := rfl
  have e12 : (RcrRES.kR25Step12 d M N P).hom = (RcrRES.kR24Step13 d M N P).hom := rfl
  have e13 : (RcrRES.kR25Step13 d M N P).hom = (RcrRES.kR24Step14 d M N P).hom := rfl
  have e14 : (RcrRES.kR25Step14 d M N P).hom = (RcrRES.kR24Step15 d M N P).hom := rfl
  have e15 : (RcrRES.kR25Step15 d M N P).hom = (RcrRES.kR24Step16 d M N P).hom := rfl
  have e16 : (RcrRES.kR25Step16 d M N P).hom = (RcrRES.kR24Step17 d M N P).hom := rfl
  have e17 : (RcrRES.kR25Step17 d M N P).hom = (RcrRES.kR24Step18 d M N P).hom := rfl
  have e18 : (RcrRES.kR25Step18 d M N P).hom = (RcrRES.kR24Step19 d M N P).hom := rfl
  have e19 : (RcrRES.kR25Step19 d M N P).hom = (RcrRES.kR24Step20 d M N P).hom := rfl
  have e20 : (RcrRES.kR25Step20 d M N P).hom = (RcrRES.kR24Step21 d M N P).hom := rfl
  simp only [RcrRES.kR24C, RcrRES.kR25C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [merge, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20]


end

end RcrRES

end TwoDualizableData

end Cattrace
