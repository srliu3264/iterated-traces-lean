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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRbrAslotStep12` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL74` (κ of the word before) and `kL75` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcRbrAslotStep12`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRbrAslotStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep12 d M N P).hom ≫ (RcRSideALeaf.kL75C d M N P).hom = (RcRSideALeaf.kL74C d M N P).hom := by
  simp only [kL74C, kL75C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL74C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL74Step3_isCast d M N P) (CastConj.cast_left (kL74Step4_isCast d M N P) (CastConj.cast_left (kL74Step5_isCast d M N P) (CastConj.cast_left (kL74Step6_isCast d M N P) (CastConj.cast_left (kL74Step7_isCast d M N P) (CastConj.cast_left (kL74Step8_isCast d M N P) (CastConj.cast_left (kL74Step9_isCast d M N P) (CastConj.cast_left (kL74Step10_isCast d M N P) (CastConj.cast_left (kL74Step11_isCast d M N P) (CastConj.comp_left (kL75Step2_isCast d M N P) (CastConj.comp_left (kL75Step3_isCast d M N P) (CastConj.comp_left (kL75Step4_isCast d M N P) (CastConj.comp_left (kL75Step5_isCast d M N P) (CastConj.comp_left (kL75Step6_isCast d M N P) (CastConj.comp_left (kL75Step7_isCast d M N P) (CastConj.comp_left (kL75Step8_isCast d M N P) (CastConj.comp_left (kL75Step9_isCast d M N P) (CastConj.comp_left (kL75Step10_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
