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
# rcrRES: the κ-square of the Σ step `rcgStep5` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR26` (κ of the word before) and `kR27` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (`Cc`, `Ey`) at the intermediate words of κ(w) = `kR26`, each a 2-cell `kR26Word_j ⟶ kR27Word_j`; it is κ(w)'s own step `kR26Step4`, where the two runs meet. -/

/-- The carried swap (`Cc`, `Ey`) at `kR26Word1`. -/
private noncomputable def rcgStep5_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR26Word1 d M N P ⟶ RcrRES.kR27Word1 d M N P :=
  ((α_ _ _ _).inv ≫ (srcEmptyPast d.evDual d.coev).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))))))))) ≫ (α_ _ _ _).hom)

/-- The carried swap (`Cc`, `Ey`) at `kR26Word2`. -/
private noncomputable def rcgStep5_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR26Word2 d M N P ⟶ RcrRES.kR27Word2 d M N P :=
  ((α_ _ _ _).inv ≫ (srcEmptyPast d.evDual d.coev).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ ((𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.coevDual) ≫ runit A)) ≫ (d.ev))))))))))) ≫ (α_ _ _ _).hom)

/-- The carried swap (`Cc`, `Ey`) at `kR26Word3`. -/
private noncomputable def rcgStep5_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcrRES.kR26Word3 d M N P ⟶ RcrRES.kR27Word3 d M N P :=
  ((α_ _ _ _).inv ≫ (srcEmptyPast d.evDual d.coev).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ≫ ((assocInv d.dual A (A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (d.coevDual))))))))))) ≫ (α_ _ _ _).hom)

/-- The Σ-sequences differ: κ(w) [('C2', 'M'), ('C2', 'E6'), ('Ey', 'Cc'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')], the side [('Ey', 'Cc'), ('C2', 'M'), ('C2', 'E6'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep5 d M N P).hom ≫ (RcrRES.kR27C d M N P).hom = (RcrRES.kR26C d M N P).hom := by
  have eA1 : RcrRES.kR27Aux1 d M N P = RcrRES.kR26Aux1 d M N P := rfl
  have eA2 : RcrRES.kR27Aux2 d M N P = RcrRES.kR26Aux2 d M N P := rfl
  have far1 : (rcgStep5 d M N P).hom ≫ (RcrRES.kR27Step1 d M N P).hom = (RcrRES.kR26Step1 d M N P).hom ≫ rcgStep5_aux_S1 d M N P := by
    simp only [rcgStep5, rcgStep5_aux_S1, RcrRES.kR26Step1, RcrRES.kR27Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange M ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)).hom ▷ ((braid A d.dual) ≫ (d.ev)) ≫ (α_ _ _ _).hom))))))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far2 : rcgStep5_aux_S1 d M N P ≫ (RcrRES.kR27Step2 d M N P).hom = (RcrRES.kR26Step2 d M N P).hom ≫ rcgStep5_aux_S2 d M N P := by
    simp only [rcgStep5_aux_S1, rcgStep5_aux_S2, RcrRES.kR26Step2, RcrRES.kR27Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [eA1]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ◁ (((α_ _ _ _).inv ≫ (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR26Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm).hom ▷ (d.ev) ≫ (α_ _ _ _).hom)))))))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have far3 : rcgStep5_aux_S2 d M N P ≫ (RcrRES.kR27Step3 d M N P).hom = (RcrRES.kR26Step3 d M N P).hom ≫ rcgStep5_aux_S3 d M N P := by
    simp only [rcgStep5_aux_S2, rcgStep5_aux_S3, RcrRES.kR26Step3, RcrRES.kR27Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    try simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ◁ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ◁ ((sinkTopEmptyPast d.ev d.coevDual).hom)))))))))))
    try simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom] at T
    exact T
  have mg : rcgStep5_aux_S3 d M N P = (RcrRES.kR26Step4 d M N P).hom := by
    simp only [rcgStep5_aux_S3, RcrRES.kR26Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  have e4 : (RcrRES.kR27Step4 d M N P).hom = (RcrRES.kR26Step5 d M N P).hom := rfl
  have e5 : (RcrRES.kR27Step5 d M N P).hom = (RcrRES.kR26Step6 d M N P).hom := rfl
  have e6 : (RcrRES.kR27Step6 d M N P).hom = (RcrRES.kR26Step7 d M N P).hom := rfl
  have e7 : (RcrRES.kR27Step7 d M N P).hom = (RcrRES.kR26Step8 d M N P).hom := rfl
  have e8 : (RcrRES.kR27Step8 d M N P).hom = (RcrRES.kR26Step9 d M N P).hom := rfl
  have e9 : (RcrRES.kR27Step9 d M N P).hom = (RcrRES.kR26Step10 d M N P).hom := rfl
  have e10 : (RcrRES.kR27Step10 d M N P).hom = (RcrRES.kR26Step11 d M N P).hom := rfl
  have e11 : (RcrRES.kR27Step11 d M N P).hom = (RcrRES.kR26Step12 d M N P).hom := rfl
  have e12 : (RcrRES.kR27Step12 d M N P).hom = (RcrRES.kR26Step13 d M N P).hom := rfl
  have e13 : (RcrRES.kR27Step13 d M N P).hom = (RcrRES.kR26Step14 d M N P).hom := rfl
  have e14 : (RcrRES.kR27Step14 d M N P).hom = (RcrRES.kR26Step15 d M N P).hom := rfl
  have e15 : (RcrRES.kR27Step15 d M N P).hom = (RcrRES.kR26Step16 d M N P).hom := rfl
  have e16 : (RcrRES.kR27Step16 d M N P).hom = (RcrRES.kR26Step17 d M N P).hom := rfl
  have e17 : (RcrRES.kR27Step17 d M N P).hom = (RcrRES.kR26Step18 d M N P).hom := rfl
  have e18 : (RcrRES.kR27Step18 d M N P).hom = (RcrRES.kR26Step19 d M N P).hom := rfl
  simp only [RcrRES.kR26C, RcrRES.kR27C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [mg, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]


end

end RcrRES

end TwoDualizableData

end Cattrace
