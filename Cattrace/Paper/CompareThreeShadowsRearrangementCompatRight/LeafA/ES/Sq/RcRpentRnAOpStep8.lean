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
# rcR_sideA_leaf: the κ-square of the Σ step `rcRpentRnAOpStep8` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR53` (κ of the word before) and `kR54` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcRpentRnAOpStep8`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRpentRnAOpStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep8 d M N P).hom ≫ (RcRSideALeaf.kR54C d M N P).hom = (RcRSideALeaf.kR53C d M N P).hom := by
  simp only [kR53C, kR54C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR53C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR53Step3_isCast d M N P) (CastConj.comp_left (kR54Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR53Step21_isCast d M N P) (CastConj.comp_left (kR54Step20_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR53Step24_isCast d M N P) (CastConj.comp_left (kR54Step23_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR53Step26_isCast d M N P) (CastConj.comp_left (kR54Step25_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR53Step28_isCast d M N P) (CastConj.comp_left (kR54Step27_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
