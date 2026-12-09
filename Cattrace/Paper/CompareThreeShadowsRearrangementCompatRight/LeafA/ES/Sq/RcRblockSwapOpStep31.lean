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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRblockSwapOpStep31` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR30` (κ of the word before) and `kR31` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (E8 M) at the intermediate words of κ(w) = `kR30`, each a 2-cell `kR30Word_j ⟶ kR31Word_j`; after the last reordered pair it is κ(w)'s own step `kR30Step6`. -/

/-- The carried swap (E8 M) at `kR30Word1`. -/
noncomputable def rcRblockSwapOpStep31_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR30Word1 d M N P ⟶ RcRSideALeaf.kR31Word1 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))

/-- The carried swap (E8 M) at `kR30Word2`. -/
noncomputable def rcRblockSwapOpStep31_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR30Word2 d M N P ⟶ RcRSideALeaf.kR31Word2 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))

/-- The carried swap (E8 M) at `kR30Word3`. -/
noncomputable def rcRblockSwapOpStep31_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR30Word3 d M N P ⟶ RcRSideALeaf.kR31Word3 d M N P :=
  d.evDual ◁ ((braid d.dual A) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))

/-- The carried swap (E8 M) at `kR30Word4`. -/
noncomputable def rcRblockSwapOpStep31_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR30Word4 d M N P ⟶ RcRSideALeaf.kR31Word4 d M N P :=
  d.evDual ◁ ((lunitInv (d.dual ⊗ A) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('M', 'E8'), ('C1', 'E8'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('E6', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6'), ('Ed', 'C7'), ('Ca', 'E6'), ('Ca', 'C7')], the side [('M', 'E8'), ('N', 'Cc'), ('Ca', 'Cc'), ('Eb', 'Cc'), ('Ey', 'Cc'), ('C1', 'E8'), ('Ed', 'E8'), ('N', 'E8'), ('Ca', 'E8'), ('Eb', 'E8'), ('Ey', 'E8'), ('Ed', 'C1'), ('N', 'C1'), ('Ca', 'C1'), ('Ed', 'M'), ('N', 'M'), ('Ca', 'M'), ('Ca', 'N'), ('C7', 'P'), ('E6', 'P'), ('Ed', 'P'), ('Ca', 'P'), ('Ed', 'E6'), ('Ed', 'C7'), ('Ca', 'E6'), ('Ca', 'C7')]. -/
@[reassoc]
theorem kapSq_rcRblockSwapOpStep31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRblockSwapOpStep31 d M N P).hom ≫ (RcRSideALeaf.kR31C d M N P).hom = (RcRSideALeaf.kR30C d M N P).hom := by
  have far1 : (rcRblockSwapOpStep31 d M N P).hom ≫ (RcRSideALeaf.kR31Step1 d M N P).hom = (RcRSideALeaf.kR30Step1 d M N P).hom ≫ rcRblockSwapOpStep31_aux_S1 d M N P := by
    simp only [rcRblockSwapOpStep31, rcRblockSwapOpStep31_aux_S1, RcRSideALeaf.kR30Step1, RcRSideALeaf.kR31Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (N ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))
    exact T.symm
  have far2 : rcRblockSwapOpStep31_aux_S1 d M N P ≫ (RcRSideALeaf.kR31Step2 d M N P).hom = (RcRSideALeaf.kR30Step2 d M N P).hom ≫ rcRblockSwapOpStep31_aux_S2 d M N P := by
    simp only [rcRblockSwapOpStep31_aux_S1, rcRblockSwapOpStep31_aux_S2, RcRSideALeaf.kR30Step2, RcRSideALeaf.kR31Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (z)))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))))
    exact T.symm
  have far3 : rcRblockSwapOpStep31_aux_S2 d M N P ≫ (RcRSideALeaf.kR31Step3 d M N P).hom = (RcRSideALeaf.kR30Step3 d M N P).hom ≫ rcRblockSwapOpStep31_aux_S3 d M N P := by
    simp only [rcRblockSwapOpStep31_aux_S2, rcRblockSwapOpStep31_aux_S3, RcRSideALeaf.kR30Step3, RcRSideALeaf.kR31Step3, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ ((braid d.dual A) ◁ (z))) (sigma_far_comm (srcBottomPast d.coev (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))
    exact T.symm
  have far4 : rcRblockSwapOpStep31_aux_S3 d M N P ≫ (RcRSideALeaf.kR31Step4 d M N P).hom = (RcRSideALeaf.kR30Step4 d M N P).hom ≫ rcRblockSwapOpStep31_aux_S4 d M N P := by
    simp only [rcRblockSwapOpStep31_aux_S3, rcRblockSwapOpStep31_aux_S4, RcRSideALeaf.kR30Step4, RcRSideALeaf.kR31Step4, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.evDual ◁ (z)) (sigma_far_comm (srcBottomPast d.coev (braid d.dual A)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom))))))))
    exact T.symm
  have far5 : rcRblockSwapOpStep31_aux_S4 d M N P ≫ (RcRSideALeaf.kR31Step5 d M N P).hom = (RcRSideALeaf.kR30Step5 d M N P).hom ≫ (RcRSideALeaf.kR30Step6 d M N P).hom := by
    simp only [rcRblockSwapOpStep31_aux_S4, RcRSideALeaf.kR30Step6, RcRSideALeaf.kR30Step5, RcRSideALeaf.kR31Step5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    have T := congrArg (fun z => z) (sigma_far_comm (srcEmptyPast d.evDual d.coev) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid d.dual A))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual))))) ≫ (α_ _ _ _).hom)))))))))
    exact T.symm
  have e6 : (RcRSideALeaf.kR31Step6 d M N P).hom = (RcRSideALeaf.kR30Step7 d M N P).hom := rfl
  have e7 : (RcRSideALeaf.kR31Step7 d M N P).hom = (RcRSideALeaf.kR30Step8 d M N P).hom := rfl
  have e8 : (RcRSideALeaf.kR31Step8 d M N P).hom = (RcRSideALeaf.kR30Step9 d M N P).hom := rfl
  have e9 : (RcRSideALeaf.kR31Step9 d M N P).hom = (RcRSideALeaf.kR30Step10 d M N P).hom := rfl
  have e10 : (RcRSideALeaf.kR31Step10 d M N P).hom = (RcRSideALeaf.kR30Step11 d M N P).hom := rfl
  have e11 : (RcRSideALeaf.kR31Step11 d M N P).hom = (RcRSideALeaf.kR30Step12 d M N P).hom := rfl
  have e12 : (RcRSideALeaf.kR31Step12 d M N P).hom = (RcRSideALeaf.kR30Step13 d M N P).hom := rfl
  have e13 : (RcRSideALeaf.kR31Step13 d M N P).hom = (RcRSideALeaf.kR30Step14 d M N P).hom := rfl
  have e14 : (RcRSideALeaf.kR31Step14 d M N P).hom = (RcRSideALeaf.kR30Step15 d M N P).hom := rfl
  have e15 : (RcRSideALeaf.kR31Step15 d M N P).hom = (RcRSideALeaf.kR30Step16 d M N P).hom := rfl
  have e16 : (RcRSideALeaf.kR31Step16 d M N P).hom = (RcRSideALeaf.kR30Step17 d M N P).hom := rfl
  have e17 : (RcRSideALeaf.kR31Step17 d M N P).hom = (RcRSideALeaf.kR30Step18 d M N P).hom := rfl
  have e18 : (RcRSideALeaf.kR31Step18 d M N P).hom = (RcRSideALeaf.kR30Step19 d M N P).hom := rfl
  have e19 : (RcRSideALeaf.kR31Step19 d M N P).hom = (RcRSideALeaf.kR30Step20 d M N P).hom := rfl
  have e20 : (RcRSideALeaf.kR31Step20 d M N P).hom = (RcRSideALeaf.kR30Step21 d M N P).hom := rfl
  have e21 : (RcRSideALeaf.kR31Step21 d M N P).hom = (RcRSideALeaf.kR30Step22 d M N P).hom := rfl
  have e22 : (RcRSideALeaf.kR31Step22 d M N P).hom = (RcRSideALeaf.kR30Step23 d M N P).hom := rfl
  have e23 : (RcRSideALeaf.kR31Step23 d M N P).hom = (RcRSideALeaf.kR30Step24 d M N P).hom := rfl
  have e24 : (RcRSideALeaf.kR31Step24 d M N P).hom = (RcRSideALeaf.kR30Step25 d M N P).hom := rfl
  have e25 : (RcRSideALeaf.kR31Step25 d M N P).hom = (RcRSideALeaf.kR30Step26 d M N P).hom := rfl
  have e26 : (RcRSideALeaf.kR31Step26 d M N P).hom = (RcRSideALeaf.kR30Step27 d M N P).hom := rfl
  have e27 : (RcRSideALeaf.kR31Step27 d M N P).hom = (RcRSideALeaf.kR30Step28 d M N P).hom := rfl
  have e28 : (RcRSideALeaf.kR31Step28 d M N P).hom = (RcRSideALeaf.kR30Step29 d M N P).hom := rfl
  have e29 : (RcRSideALeaf.kR31Step29 d M N P).hom = (RcRSideALeaf.kR30Step30 d M N P).hom := rfl
  have e30 : (RcRSideALeaf.kR31Step30 d M N P).hom = (RcRSideALeaf.kR30Step31 d M N P).hom := rfl
  simp only [RcRSideALeaf.kR30C, RcRSideALeaf.kR31C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [reassoc_of% far3]
  rw [reassoc_of% far4]
  rw [reassoc_of% far5]
  rw [e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
