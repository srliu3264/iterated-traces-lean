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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRpentRnAOpStep24` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR69` (κ of the word before) and `kR70` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcRpentRnAOpStep24`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRpentRnAOpStep24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep24 d M N P).hom ≫ (RcRSideALeaf.kR70C d M N P).hom = (RcRSideALeaf.kR69C d M N P).hom := by
  simp only [kR69C, kR70C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR69C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step6_isCast d M N P) (CastConj.cast_left (kR69Step7_isCast d M N P) (CastConj.cast_left (kR69Step8_isCast d M N P) (CastConj.comp_left (kR70Step5_isCast d M N P) (CastConj.comp_left (kR70Step6_isCast d M N P) (CastConj.comp_left (kR70Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step15_isCast d M N P) (CastConj.cast_left (kR69Step16_isCast d M N P) (CastConj.cast_left (kR69Step17_isCast d M N P) (CastConj.comp_left (kR70Step14_isCast d M N P) (CastConj.comp_left (kR70Step15_isCast d M N P) (CastConj.comp_left (kR70Step16_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step20_isCast d M N P) (CastConj.cast_left (kR69Step21_isCast d M N P) (CastConj.cast_left (kR69Step22_isCast d M N P) (CastConj.comp_left (kR70Step19_isCast d M N P) (CastConj.comp_left (kR70Step20_isCast d M N P) (CastConj.comp_left (kR70Step21_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step26_isCast d M N P) (CastConj.cast_left (kR69Step27_isCast d M N P) (CastConj.cast_left (kR69Step28_isCast d M N P) (CastConj.comp_left (kR70Step25_isCast d M N P) (CastConj.comp_left (kR70Step26_isCast d M N P) (CastConj.comp_left (kR70Step27_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step30_isCast d M N P) (CastConj.comp_left (kR70Step29_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step32_isCast d M N P) (CastConj.comp_left (kR70Step31_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step34_isCast d M N P) (CastConj.cast_left (kR69Step35_isCast d M N P) (CastConj.cast_left (kR69Step36_isCast d M N P) (CastConj.cast_left (kR69Step37_isCast d M N P) (CastConj.comp_left (kR70Step33_isCast d M N P) (CastConj.comp_left (kR70Step34_isCast d M N P) (CastConj.comp_left (kR70Step35_isCast d M N P) (CastConj.comp_left (kR70Step36_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR69Step39_isCast d M N P) (CastConj.comp_left (kR70Step38_isCast d M N P) (CastConj.refl _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
