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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep16` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR87` (κ of the word before) and `kR88` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrBslotStep16`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep16 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep16 d M N P).hom ≫ (RcLSideBLeaf.kR88C d M N P).hom = (RcLSideBLeaf.kR87C d M N P).hom := by
  simp only [kR87C, kR88C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR87C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR87Step5_isCast d M N P) (CastConj.comp_left (kR88Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR87Step7_isCast d M N P) (CastConj.comp_left (kR88Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR88Step10_isCast d M N P) (IsCast.comp (kR88Step11_isCast d M N P) (IsCast.comp (kR88Step12_isCast d M N P) (IsCast.comp (kR88Step13_isCast d M N P) (IsCast.comp (kR88Step14_isCast d M N P) (IsCast.comp (kR88Step15_isCast d M N P) (IsCast.comp (kR88Step16_isCast d M N P) (IsCast.comp (kR88Step17_isCast d M N P) (IsCast.comp (kR88Step18_isCast d M N P) (IsCast.comp (kR88Step19_isCast d M N P) (kR88Step20_isCast d M N P)))))))))))) (IsCast.comp (kR87Step11_isCast d M N P) (IsCast.comp (kR87Step12_isCast d M N P) (IsCast.comp (kR87Step13_isCast d M N P) (IsCast.comp (kR87Step14_isCast d M N P) (IsCast.comp (kR87Step15_isCast d M N P) (IsCast.comp (kR87Step16_isCast d M N P) (IsCast.comp (kR87Step17_isCast d M N P) (IsCast.comp (kR87Step18_isCast d M N P) (IsCast.comp (kR87Step19_isCast d M N P) (IsCast.comp (kR87Step20_isCast d M N P) (kR87Step21_isCast d M N P))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
