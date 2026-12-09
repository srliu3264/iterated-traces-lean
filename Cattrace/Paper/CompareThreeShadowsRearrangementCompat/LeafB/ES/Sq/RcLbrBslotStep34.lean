import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep34` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR105` (κ of the word before) and `kR106` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **κ-square of the Σ step `rcLbrBslotStep34`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep34 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep34 d M N P).hom ≫ (RcLSideBLeaf.kR106C d M N P).hom = (RcLSideBLeaf.kR105C d M N P).hom := by
  simp only [kR105C, kR106C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR105C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR106Step3_isCast d M N P) (IsCast.comp (kR106Step4_isCast d M N P) (IsCast.comp (kR106Step5_isCast d M N P) (IsCast.comp (kR106Step6_isCast d M N P) (IsCast.comp (kR106Step7_isCast d M N P) (IsCast.comp (kR106Step8_isCast d M N P) (IsCast.comp (kR106Step9_isCast d M N P) (IsCast.comp (kR106Step10_isCast d M N P) (IsCast.comp (kR106Step11_isCast d M N P) (IsCast.comp (kR106Step12_isCast d M N P) (IsCast.comp (kR106Step13_isCast d M N P) (IsCast.comp (kR106Step14_isCast d M N P) (IsCast.comp (kR106Step15_isCast d M N P) (kR106Step16_isCast d M N P))))))))))))))) (IsCast.comp (kR105Step4_isCast d M N P) (IsCast.comp (kR105Step5_isCast d M N P) (IsCast.comp (kR105Step6_isCast d M N P) (IsCast.comp (kR105Step7_isCast d M N P) (IsCast.comp (kR105Step8_isCast d M N P) (IsCast.comp (kR105Step9_isCast d M N P) (IsCast.comp (kR105Step10_isCast d M N P) (IsCast.comp (kR105Step11_isCast d M N P) (IsCast.comp (kR105Step12_isCast d M N P) (IsCast.comp (kR105Step13_isCast d M N P) (IsCast.comp (kR105Step14_isCast d M N P) (IsCast.comp (kR105Step15_isCast d M N P) (IsCast.comp (kR105Step16_isCast d M N P) (kR105Step17_isCast d M N P))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
