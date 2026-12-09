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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the Σ step `rcRpentRnAOpStep27` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR72` (κ of the word before) and `kR73` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcRpentRnAOpStep27`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRpentRnAOpStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep27 d M N P).hom ≫ (RcRSideALeaf.kR73C d M N P).hom = (RcRSideALeaf.kR72C d M N P).hom := by
  simp only [kR72C, kR73C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR72C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step3_isCast d M N P) (CastConj.cast_left (kR72Step4_isCast d M N P) (CastConj.cast_left (kR72Step5_isCast d M N P) (CastConj.comp_left (kR73Step2_isCast d M N P) (CastConj.comp_left (kR73Step3_isCast d M N P) (CastConj.comp_left (kR73Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step12_isCast d M N P) (CastConj.cast_left (kR72Step13_isCast d M N P) (CastConj.cast_left (kR72Step14_isCast d M N P) (CastConj.comp_left (kR73Step11_isCast d M N P) (CastConj.comp_left (kR73Step12_isCast d M N P) (CastConj.comp_left (kR73Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step17_isCast d M N P) (CastConj.cast_left (kR72Step18_isCast d M N P) (CastConj.cast_left (kR72Step19_isCast d M N P) (CastConj.comp_left (kR73Step16_isCast d M N P) (CastConj.comp_left (kR73Step17_isCast d M N P) (CastConj.comp_left (kR73Step18_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step23_isCast d M N P) (CastConj.cast_left (kR72Step24_isCast d M N P) (CastConj.cast_left (kR72Step25_isCast d M N P) (CastConj.comp_left (kR73Step22_isCast d M N P) (CastConj.comp_left (kR73Step23_isCast d M N P) (CastConj.comp_left (kR73Step24_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step27_isCast d M N P) (CastConj.comp_left (kR73Step26_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step29_isCast d M N P) (CastConj.comp_left (kR73Step28_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step31_isCast d M N P) (CastConj.cast_left (kR72Step32_isCast d M N P) (CastConj.cast_left (kR72Step33_isCast d M N P) (CastConj.cast_left (kR72Step34_isCast d M N P) (CastConj.comp_left (kR73Step30_isCast d M N P) (CastConj.comp_left (kR73Step31_isCast d M N P) (CastConj.comp_left (kR73Step32_isCast d M N P) (CastConj.comp_left (kR73Step33_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step36_isCast d M N P) (CastConj.comp_left (kR73Step35_isCast d M N P) (CastConj.refl _)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
