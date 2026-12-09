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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep17` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR88` (κ of the word before) and `kR89` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrBslotStep17`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep17 d M N P).hom ≫ (RcLSideBLeaf.kR89C d M N P).hom = (RcLSideBLeaf.kR88C d M N P).hom := by
  simp only [kR88C, kR89C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR88C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR88Step4_isCast d M N P) (CastConj.comp_left (kR89Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR88Step6_isCast d M N P) (CastConj.comp_left (kR89Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR89Step9_isCast d M N P) (IsCast.comp (kR89Step10_isCast d M N P) (IsCast.comp (kR89Step11_isCast d M N P) (IsCast.comp (kR89Step12_isCast d M N P) (IsCast.comp (kR89Step13_isCast d M N P) (IsCast.comp (kR89Step14_isCast d M N P) (IsCast.comp (kR89Step15_isCast d M N P) (IsCast.comp (kR89Step16_isCast d M N P) (IsCast.comp (kR89Step17_isCast d M N P) (IsCast.comp (kR89Step18_isCast d M N P) (kR89Step19_isCast d M N P)))))))))))) (IsCast.comp (kR88Step10_isCast d M N P) (IsCast.comp (kR88Step11_isCast d M N P) (IsCast.comp (kR88Step12_isCast d M N P) (IsCast.comp (kR88Step13_isCast d M N P) (IsCast.comp (kR88Step14_isCast d M N P) (IsCast.comp (kR88Step15_isCast d M N P) (IsCast.comp (kR88Step16_isCast d M N P) (IsCast.comp (kR88Step17_isCast d M N P) (IsCast.comp (kR88Step18_isCast d M N P) (IsCast.comp (kR88Step19_isCast d M N P) (kR88Step20_isCast d M N P)))))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
