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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRpentRnAOpStep36` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR81` (κ of the word before) and `kR82` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-! The carried swap of the hand square: the step's own swap (M Ca) at the intermediate words of κ(w) = `kR81`, each a 2-cell `kR81Word_j ⟶ kR82Word_j`; after the last reordered pair it is κ(w)'s own step `kR81Step2`. -/

set_option maxHeartbeats 1000000 in
/-- The Σ-sequences differ: κ(w) [('C7', 'C1'), ('Ca', 'M'), ('C7', 'M'), ('Ca', 'N'), ('C7', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('C7', 'P'), ('C2', 'E6'), ('Ed', 'E6'), ('Ca', 'E6'), ('C7', 'E6')], the side [('Ca', 'M'), ('C7', 'C1'), ('C7', 'M'), ('Ca', 'N'), ('C7', 'N'), ('Ed', 'P'), ('Ca', 'P'), ('C7', 'P'), ('C2', 'E6'), ('Ed', 'E6'), ('Ca', 'E6'), ('C7', 'E6')]. -/
@[reassoc]
theorem kapSq_rcRpentRnAOpStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep36 d M N P).hom ≫ (RcRSideALeaf.kR82C d M N P).hom = (RcRSideALeaf.kR81C d M N P).hom := by
  have far1 : (rcRpentRnAOpStep36 d M N P).hom ≫ (RcRSideALeaf.kR82Step1 d M N P).hom = (RcRSideALeaf.kR81Step1 d M N P).hom ≫ (RcRSideALeaf.kR81Step2 d M N P).hom := by
    simp only [rcRpentRnAOpStep36, RcRSideALeaf.kR81Step2, RcRSideALeaf.kR81Step1, RcRSideALeaf.kR82Step1, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    simp only [← Bicategory.whiskerLeft_comp]
    have T := congrArg (fun z => d.coev ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ◁ (z))))) (sigma_far_comm (srcBottomPast d.coev (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ◁ (((α_ _ _ _).inv ≫ (blockInterchange M (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ ((braid A d.dual) ≫ (d.ev)))))) ≫ (α_ _ _ _).hom))))))
    exact T.symm
  have e2 : (RcRSideALeaf.kR82Step2 d M N P).hom = (RcRSideALeaf.kR81Step3 d M N P).hom := rfl
  have e3 : (RcRSideALeaf.kR82Step3 d M N P).hom = (RcRSideALeaf.kR81Step4 d M N P).hom := rfl
  have e4 : (RcRSideALeaf.kR82Step4 d M N P).hom = (RcRSideALeaf.kR81Step5 d M N P).hom := rfl
  have e5 : (RcRSideALeaf.kR82Step5 d M N P).hom = (RcRSideALeaf.kR81Step6 d M N P).hom := rfl
  have e6 : (RcRSideALeaf.kR82Step6 d M N P).hom = (RcRSideALeaf.kR81Step7 d M N P).hom := rfl
  have e7 : (RcRSideALeaf.kR82Step7 d M N P).hom = (RcRSideALeaf.kR81Step8 d M N P).hom := rfl
  have e8 : (RcRSideALeaf.kR82Step8 d M N P).hom = (RcRSideALeaf.kR81Step9 d M N P).hom := rfl
  have e9 : (RcRSideALeaf.kR82Step9 d M N P).hom = (RcRSideALeaf.kR81Step10 d M N P).hom := rfl
  have e10 : (RcRSideALeaf.kR82Step10 d M N P).hom = (RcRSideALeaf.kR81Step11 d M N P).hom := rfl
  have e11 : (RcRSideALeaf.kR82Step11 d M N P).hom = (RcRSideALeaf.kR81Step12 d M N P).hom := rfl
  have e12 : (RcRSideALeaf.kR82Step12 d M N P).hom = (RcRSideALeaf.kR81Step13 d M N P).hom := rfl
  have e13 : (RcRSideALeaf.kR82Step13 d M N P).hom = (RcRSideALeaf.kR81Step14 d M N P).hom := rfl
  have e14 : (RcRSideALeaf.kR82Step14 d M N P).hom = (RcRSideALeaf.kR81Step15 d M N P).hom := rfl
  have e15 : (RcRSideALeaf.kR82Step15 d M N P).hom = (RcRSideALeaf.kR81Step16 d M N P).hom := rfl
  have e16 : (RcRSideALeaf.kR82Step16 d M N P).hom = (RcRSideALeaf.kR81Step17 d M N P).hom := rfl
  have e17 : (RcRSideALeaf.kR82Step17 d M N P).hom = (RcRSideALeaf.kR81Step18 d M N P).hom := rfl
  have e18 : (RcRSideALeaf.kR82Step18 d M N P).hom = (RcRSideALeaf.kR81Step19 d M N P).hom := rfl
  have e19 : (RcRSideALeaf.kR82Step19 d M N P).hom = (RcRSideALeaf.kR81Step20 d M N P).hom := rfl
  have e20 : (RcRSideALeaf.kR82Step20 d M N P).hom = (RcRSideALeaf.kR81Step21 d M N P).hom := rfl
  have e21 : (RcRSideALeaf.kR82Step21 d M N P).hom = (RcRSideALeaf.kR81Step22 d M N P).hom := rfl
  have e22 : (RcRSideALeaf.kR82Step22 d M N P).hom = (RcRSideALeaf.kR81Step23 d M N P).hom := rfl
  have e23 : (RcRSideALeaf.kR82Step23 d M N P).hom = (RcRSideALeaf.kR81Step24 d M N P).hom := rfl
  have e24 : (RcRSideALeaf.kR82Step24 d M N P).hom = (RcRSideALeaf.kR81Step25 d M N P).hom := rfl
  have e25 : (RcRSideALeaf.kR82Step25 d M N P).hom = (RcRSideALeaf.kR81Step26 d M N P).hom := rfl
  have e26 : (RcRSideALeaf.kR82Step26 d M N P).hom = (RcRSideALeaf.kR81Step27 d M N P).hom := rfl
  have e27 : (RcRSideALeaf.kR82Step27 d M N P).hom = (RcRSideALeaf.kR81Step28 d M N P).hom := rfl
  simp only [RcRSideALeaf.kR81C, RcRSideALeaf.kR82C, Iso.trans_hom]
  rw [reassoc_of% far1]
  rw [e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27]


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
