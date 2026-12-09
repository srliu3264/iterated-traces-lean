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
# rcR_sideB_leaf: the κ-square of the Σ step `rcRg1rBOpStep12` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR11` (κ of the word before) and `kR12` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcRg1rBOpStep12`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcRg1rBOpStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rBOpStep12 d M N P).hom ≫ (RcRSideBLeaf.kR12C d M N P).hom = (RcRSideBLeaf.kR11C d M N P).hom := by
  simp only [kR11C, kR12C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR11C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR11Step3_isCast d M N P) (CastConj.cast_left (kR11Step4_isCast d M N P) (CastConj.cast_left (kR11Step5_isCast d M N P) (CastConj.cast_left (kR11Step6_isCast d M N P) (CastConj.cast_left (kR11Step7_isCast d M N P) (CastConj.comp_left (kR12Step2_isCast d M N P) (CastConj.comp_left (kR12Step3_isCast d M N P) (CastConj.comp_left (kR12Step4_isCast d M N P) (CastConj.comp_left (kR12Step5_isCast d M N P) (CastConj.comp_left (kR12Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR11Step14_isCast d M N P) (CastConj.cast_left (kR11Step15_isCast d M N P) (CastConj.comp_left (kR12Step13_isCast d M N P) (CastConj.comp_left (kR12Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR11Step18_isCast d M N P) (CastConj.cast_left (kR11Step19_isCast d M N P) (CastConj.cast_left (kR11Step20_isCast d M N P) (CastConj.cast_left (kR11Step21_isCast d M N P) (CastConj.cast_left (kR11Step22_isCast d M N P) (CastConj.comp_left (kR12Step17_isCast d M N P) (CastConj.comp_left (kR12Step18_isCast d M N P) (CastConj.comp_left (kR12Step19_isCast d M N P) (CastConj.comp_left (kR12Step20_isCast d M N P) (CastConj.comp_left (kR12Step21_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR11Step24_isCast d M N P) (CastConj.cast_left (kR11Step25_isCast d M N P) (CastConj.comp_left (kR12Step23_isCast d M N P) (CastConj.comp_left (kR12Step24_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR12Step26_isCast d M N P) (kR12Step27_isCast d M N P))) (IsCast.comp (kR11Step27_isCast d M N P) (kR11Step28_isCast d M N P)))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
