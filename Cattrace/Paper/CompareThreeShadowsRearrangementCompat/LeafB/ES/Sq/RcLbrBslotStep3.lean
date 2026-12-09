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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR74` (κ of the word before) and `kR75` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrBslotStep3`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep3 d M N P).hom ≫ (RcLSideBLeaf.kR75C d M N P).hom = (RcLSideBLeaf.kR74C d M N P).hom := by
  simp only [kR74C, kR75C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR74C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step4_isCast d M N P) (CastConj.cast_left (kR74Step5_isCast d M N P) (CastConj.cast_left (kR74Step6_isCast d M N P) (CastConj.cast_left (kR74Step7_isCast d M N P) (CastConj.cast_left (kR74Step8_isCast d M N P) (CastConj.cast_left (kR74Step9_isCast d M N P) (CastConj.cast_left (kR74Step10_isCast d M N P) (CastConj.cast_left (kR74Step11_isCast d M N P) (CastConj.cast_left (kR74Step12_isCast d M N P) (CastConj.cast_left (kR74Step13_isCast d M N P) (CastConj.comp_left (kR75Step3_isCast d M N P) (CastConj.comp_left (kR75Step4_isCast d M N P) (CastConj.comp_left (kR75Step5_isCast d M N P) (CastConj.comp_left (kR75Step6_isCast d M N P) (CastConj.comp_left (kR75Step7_isCast d M N P) (CastConj.comp_left (kR75Step8_isCast d M N P) (CastConj.comp_left (kR75Step9_isCast d M N P) (CastConj.comp_left (kR75Step10_isCast d M N P) (CastConj.comp_left (kR75Step11_isCast d M N P) (CastConj.comp_left (kR75Step12_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step18_isCast d M N P) (CastConj.comp_left (kR75Step17_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step20_isCast d M N P) (CastConj.comp_left (kR75Step19_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR75Step23_isCast d M N P) (IsCast.comp (kR75Step24_isCast d M N P) (IsCast.comp (kR75Step25_isCast d M N P) (IsCast.comp (kR75Step26_isCast d M N P) (IsCast.comp (kR75Step27_isCast d M N P) (IsCast.comp (kR75Step28_isCast d M N P) (IsCast.comp (kR75Step29_isCast d M N P) (IsCast.comp (kR75Step30_isCast d M N P) (IsCast.comp (kR75Step31_isCast d M N P) (IsCast.comp (kR75Step32_isCast d M N P) (kR75Step33_isCast d M N P)))))))))))) (IsCast.comp (kR74Step24_isCast d M N P) (IsCast.comp (kR74Step25_isCast d M N P) (IsCast.comp (kR74Step26_isCast d M N P) (IsCast.comp (kR74Step27_isCast d M N P) (IsCast.comp (kR74Step28_isCast d M N P) (IsCast.comp (kR74Step29_isCast d M N P) (IsCast.comp (kR74Step30_isCast d M N P) (IsCast.comp (kR74Step31_isCast d M N P) (IsCast.comp (kR74Step32_isCast d M N P) (IsCast.comp (kR74Step33_isCast d M N P) (kR74Step34_isCast d M N P)))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
