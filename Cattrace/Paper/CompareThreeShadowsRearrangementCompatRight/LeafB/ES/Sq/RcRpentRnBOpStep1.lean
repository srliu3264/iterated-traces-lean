import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts6
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P33
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideB_leaf: the κ-square of the Σ step `rcRpentRnBOpStep1` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL1` (κ of the word before) and `kL2` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **κ-square of the Σ step `rcRpentRnBOpStep1`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRpentRnBOpStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnBOpStep1 d M N P).hom ≫ (RcRSideBLeaf.kL2C d M N P).hom = (RcRSideBLeaf.kL1C d M N P).hom := by
  simp only [kL1C, kL2C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL1C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL1Step2_isCast d M N P) (CastConj.cast_left (kL1Step3_isCast d M N P) (CastConj.cast_left (kL1Step4_isCast d M N P) (CastConj.comp_left (kL2Step1_isCast d M N P) (CastConj.comp_left (kL2Step2_isCast d M N P) (CastConj.comp_left (kL2Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL1Step18_isCast d M N P) (CastConj.cast_left (kL1Step19_isCast d M N P) (CastConj.cast_left (kL1Step20_isCast d M N P) (CastConj.comp_left (kL2Step17_isCast d M N P) (CastConj.comp_left (kL2Step18_isCast d M N P) (CastConj.comp_left (kL2Step19_isCast d M N P) (CastConj.refl _))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
