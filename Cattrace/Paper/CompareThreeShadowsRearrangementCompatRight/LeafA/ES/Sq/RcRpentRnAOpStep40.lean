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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRpentRnAOpStep40` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR85` (κ of the word before) and `kR86` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (N Ca) at the intermediate words of κ(w) = `kR85`, each a 2-cell `kR85Word_j ⟶ kR86Word_j`; after the last reordered pair it is κ(w)'s own step `kR85Step3`. -/

/-- The carried swap (N Ca) at `kR85Word1`. -/
noncomputable def rcRpentRnAOpStep40_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    RcRSideALeaf.kR85Word1 d M N P ⟶ RcRSideALeaf.kR86Word1 d M N P :=
  d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (N ⊗ₘ 𝟙 d.dual)).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))))))))

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('C7', 'C1'), ('C7', 'M'), ('Ca', 'N'), ('C7', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('C7', 'P'), ('C2', 'E6'), ('Ed', 'E6'), ('Ca', 'E6'), ('C7', 'E6')], the side [('Ca', 'N'), ('C7', 'C1'), ('C7', 'M'), ('C7', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('C7', 'P'), ('C2', 'E6'), ('Ed', 'E6'), ('Ca', 'E6'), ('C7', 'E6')]. -/
@[reassoc]
theorem kapSq_rcRpentRnAOpStep40 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep40 d M N P).hom ≫ (RcRSideALeaf.kR86C d M N P).hom = (RcRSideALeaf.kR85C d M N P).hom := by
  have far1 : (rcRpentRnAOpStep40 d M N P).hom ≫ (RcRSideALeaf.kR86Step1 d M N P).hom = (RcRSideALeaf.kR85Step1 d M N P).hom ≫ rcRpentRnAOpStep40_aux_S1 d M N P := by
    simp only [rcRpentRnAOpStep40, rcRpentRnAOpStep40_aux_S1, RcRSideALeaf.kR85Step1, RcRSideALeaf.kR86Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ((M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (N ⊗ₘ 𝟙 d.dual)).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom)))))))
    exact T.symm
  have far2 : rcRpentRnAOpStep40_aux_S1 d M N P ≫ (RcRSideALeaf.kR86Step2 d M N P).hom = (RcRSideALeaf.kR85Step2 d M N P).hom ≫ (RcRSideALeaf.kR85Step3 d M N P).hom := by
    simp only [rcRpentRnAOpStep40_aux_S1, RcRSideALeaf.kR85Step3, RcRSideALeaf.kR85Step2, RcRSideALeaf.kR86Step2, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ (z)))))) (sigma_far_comm (blockInterchange M (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual ((sinkBottomPast d.coevDual (N ⊗ₘ 𝟙 d.dual)).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev))))) ≫ (α_ _ _ _).hom))))))
    exact T.symm
  have e3 : (RcRSideALeaf.kR86Step3 d M N P).hom = (RcRSideALeaf.kR85Step4 d M N P).hom := rfl
  have e4 : (RcRSideALeaf.kR86Step4 d M N P).hom = (RcRSideALeaf.kR85Step5 d M N P).hom := rfl
  have e5 : (RcRSideALeaf.kR86Step5 d M N P).hom = (RcRSideALeaf.kR85Step6 d M N P).hom := rfl
  have e6 : (RcRSideALeaf.kR86Step6 d M N P).hom = (RcRSideALeaf.kR85Step7 d M N P).hom := rfl
  have e7 : (RcRSideALeaf.kR86Step7 d M N P).hom = (RcRSideALeaf.kR85Step8 d M N P).hom := rfl
  have e8 : (RcRSideALeaf.kR86Step8 d M N P).hom = (RcRSideALeaf.kR85Step9 d M N P).hom := rfl
  have e9 : (RcRSideALeaf.kR86Step9 d M N P).hom = (RcRSideALeaf.kR85Step10 d M N P).hom := rfl
  have e10 : (RcRSideALeaf.kR86Step10 d M N P).hom = (RcRSideALeaf.kR85Step11 d M N P).hom := rfl
  have e11 : (RcRSideALeaf.kR86Step11 d M N P).hom = (RcRSideALeaf.kR85Step12 d M N P).hom := rfl
  have e12 : (RcRSideALeaf.kR86Step12 d M N P).hom = (RcRSideALeaf.kR85Step13 d M N P).hom := rfl
  have e13 : (RcRSideALeaf.kR86Step13 d M N P).hom = (RcRSideALeaf.kR85Step14 d M N P).hom := rfl
  have e14 : (RcRSideALeaf.kR86Step14 d M N P).hom = (RcRSideALeaf.kR85Step15 d M N P).hom := rfl
  have e15 : (RcRSideALeaf.kR86Step15 d M N P).hom = (RcRSideALeaf.kR85Step16 d M N P).hom := rfl
  have e16 : (RcRSideALeaf.kR86Step16 d M N P).hom = (RcRSideALeaf.kR85Step17 d M N P).hom := rfl
  have e17 : (RcRSideALeaf.kR86Step17 d M N P).hom = (RcRSideALeaf.kR85Step18 d M N P).hom := rfl
  have e18 : (RcRSideALeaf.kR86Step18 d M N P).hom = (RcRSideALeaf.kR85Step19 d M N P).hom := rfl
  have e19 : (RcRSideALeaf.kR86Step19 d M N P).hom = (RcRSideALeaf.kR85Step20 d M N P).hom := rfl
  have e20 : (RcRSideALeaf.kR86Step20 d M N P).hom = (RcRSideALeaf.kR85Step21 d M N P).hom := rfl
  have e21 : (RcRSideALeaf.kR86Step21 d M N P).hom = (RcRSideALeaf.kR85Step22 d M N P).hom := rfl
  have e22 : (RcRSideALeaf.kR86Step22 d M N P).hom = (RcRSideALeaf.kR85Step23 d M N P).hom := rfl
  have e23 : (RcRSideALeaf.kR86Step23 d M N P).hom = (RcRSideALeaf.kR85Step24 d M N P).hom := rfl
  simp only [RcRSideALeaf.kR85C, RcRSideALeaf.kR86C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [reassoc_of% far2]
  rw [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
