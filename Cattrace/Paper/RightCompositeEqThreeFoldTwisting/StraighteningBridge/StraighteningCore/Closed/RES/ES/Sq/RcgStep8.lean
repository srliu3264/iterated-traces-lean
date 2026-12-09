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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SortProper
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.KC.P35
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcrRES: the κ-square of the Σ step `rcgStep8` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR29` (κ of the word before) and `kR30` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The connecting rewriting of the square (T1OPEN, gen3.py): [rcgStep8] ≫ κ(w′) = κ(w) as reduced words of the same permutation of the letters; 3 elementary moves (3 far commutations, 0 hexagons), every intermediate cell spelled by the engine. -/



/-- A cell of the connecting run (`E8` past `Ca`). -/
private noncomputable def rcgStep8_aux_C1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR29Word1 d M N P ≅ RcrRES.kR30Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))))

/-- A cell of the connecting run (`E8` past `Ca`). -/
private noncomputable def rcgStep8_aux_C2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR29Word2 d M N P ≅ RcrRES.kR30Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) _ ≪≫ α_ _ _ _)))))

/-- The side run's bookkeeping cell `kR30Aux1` is κ(w)'s `kR29Aux1` (identical texts). -/
private theorem rcgStep8_aux_eA1 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR30Aux1 d M N P = RcrRES.kR29Aux1 d M N P := rfl

/-- The side run's bookkeeping cell `kR30Aux2` is κ(w)'s `kR29Aux2` (identical texts). -/
private theorem rcgStep8_aux_eA2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcrRES.kR30Aux2 d M N P = RcrRES.kR29Aux2 d M N P := rfl

/-- Move 1: far commutation of the swaps at depths 4 and 9. -/
private theorem rcgStep8_aux_m1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep8 d M N P).hom ≫ (RcrRES.kR30Step1 d M N P).hom = (RcrRES.kR29Step1 d M N P).hom ≫ (rcgStep8_aux_C1 d M N P).hom := by
  simp only [rcgStep8, RcrRES.kR30Step1, RcrRES.kR29Step1, rcgStep8_aux_C1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange M ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)).hom ▷ ((braid A d.dual) ≫ (d.ev)) ≫ (α_ _ _ _).hom))))))
  exact T

/-- Move 2: far commutation of the swaps at depths 4 and 10. -/
private theorem rcgStep8_aux_m2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep8_aux_C1 d M N P).hom ≫ (RcrRES.kR30Step2 d M N P).hom = (RcrRES.kR29Step2 d M N P).hom ≫ (rcgStep8_aux_C2 d M N P).hom := by
  simp only [rcgStep8_aux_C1, RcrRES.kR30Step2, RcrRES.kR29Step2, rcgStep8_aux_C2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ◁ (((α_ _ _ _).inv ≫ (whiskerRightIso (topPairUnnest A d.dual d.coevDual) (braid A d.dual) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual)) (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) (runitNat (braid A d.dual)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange (braid A d.dual) d.coevDual) (runit (d.dual ⊗ A)) ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (RcrRES.kR29Aux1 d M N P) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.coevDual) ≫ runit (d.dual ⊗ A)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) (topPairUnnest d.dual A d.coevDual).symm).hom ▷ (d.ev) ≫ (α_ _ _ _).hom)))))))
  exact T

/-- Move 3: far commutation of the swaps at depths 4 and 11. -/
private theorem rcgStep8_aux_m3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep8_aux_C2 d M N P).hom ≫ (RcrRES.kR30Step3 d M N P).hom = (RcrRES.kR29Step3 d M N P).hom ≫ (RcrRES.kR29Step4 d M N P).hom := by
  simp only [rcgStep8_aux_C2, RcrRES.kR30Step3, RcrRES.kR29Step3, RcrRES.kR29Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [← Bicategory.whiskerLeft_comp]
  have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ (z))))) (sigma_far_comm (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ◁ ((((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc d.dual A (A ⊗ d.dual))) ◁ ((sinkTopEmptyPast d.ev d.coevDual).hom)))))))
  exact T

/-- Position 4 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e4 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step4 d M N P).hom = (RcrRES.kR29Step5 d M N P).hom := rfl

/-- Position 5 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e5 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step5 d M N P).hom = (RcrRES.kR29Step6 d M N P).hom := rfl

/-- Position 6 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e6 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step6 d M N P).hom = (RcrRES.kR29Step7 d M N P).hom := rfl

/-- Position 7 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e7 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step7 d M N P).hom = (RcrRES.kR29Step8 d M N P).hom := rfl

/-- Position 8 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e8 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step8 d M N P).hom = (RcrRES.kR29Step9 d M N P).hom := rfl

/-- Position 9 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e9 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step9 d M N P).hom = (RcrRES.kR29Step10 d M N P).hom := rfl

/-- Position 10 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e10 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step10 d M N P).hom = (RcrRES.kR29Step11 d M N P).hom := rfl

/-- Position 11 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e11 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step11 d M N P).hom = (RcrRES.kR29Step12 d M N P).hom := rfl

/-- Position 12 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e12 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step12 d M N P).hom = (RcrRES.kR29Step13 d M N P).hom := rfl

/-- Position 13 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e13 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step13 d M N P).hom = (RcrRES.kR29Step14 d M N P).hom := rfl

/-- Position 14 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e14 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step14 d M N P).hom = (RcrRES.kR29Step15 d M N P).hom := rfl

/-- Position 15 of the chain is untouched by the moves: the side run's cell is κ(w)'s cell under another name (identical texts). -/
private theorem rcgStep8_aux_e15 (d : TwoDualizableData A) (M N P : A ⟶ A) : (RcrRES.kR30Step15 d M N P).hom = (RcrRES.kR29Step16 d M N P).hom := rfl

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('C2', 'M'), ('C2', 'E6'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')], the side [('Ca', 'E8'), ('C2', 'M'), ('C2', 'E6'), ('Eb', 'E8'), ('Ey', 'E8'), ('P', 'M'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6')]. -/
@[reassoc]
theorem kapSq_rcgStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep8 d M N P).hom ≫ (RcrRES.kR30C d M N P).hom = (RcrRES.kR29C d M N P).hom := by
  simp only [RcrRES.kR29C, RcrRES.kR30C, Iso.trans_hom]
  rw [reassoc_of% (rcgStep8_aux_m1 d M N P)]
  rw [reassoc_of% (rcgStep8_aux_m2 d M N P)]
  rw [reassoc_of% (rcgStep8_aux_m3 d M N P)]
  rw [rcgStep8_aux_e4 d M N P, rcgStep8_aux_e5 d M N P, rcgStep8_aux_e6 d M N P, rcgStep8_aux_e7 d M N P, rcgStep8_aux_e8 d M N P, rcgStep8_aux_e9 d M N P, rcgStep8_aux_e10 d M N P, rcgStep8_aux_e11 d M N P, rcgStep8_aux_e12 d M N P, rcgStep8_aux_e13 d M N P, rcgStep8_aux_e14 d M N P, rcgStep8_aux_e15 d M N P]


end

end RcrRES

end TwoDualizableData

end Cattrace
