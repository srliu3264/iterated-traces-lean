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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep1` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR72` (κ of the word before) and `kR73` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrBslotStep1`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep1 d M N P).hom ≫ (RcLSideBLeaf.kR73C d M N P).hom = (RcLSideBLeaf.kR72C d M N P).hom := by
  simp only [kR72C, kR73C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR72C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step2_isCast d M N P) (CastConj.comp_left (kR73Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step6_isCast d M N P) (CastConj.cast_left (kR72Step7_isCast d M N P) (CastConj.cast_left (kR72Step8_isCast d M N P) (CastConj.cast_left (kR72Step9_isCast d M N P) (CastConj.cast_left (kR72Step10_isCast d M N P) (CastConj.cast_left (kR72Step11_isCast d M N P) (CastConj.cast_left (kR72Step12_isCast d M N P) (CastConj.cast_left (kR72Step13_isCast d M N P) (CastConj.cast_left (kR72Step14_isCast d M N P) (CastConj.cast_left (kR72Step15_isCast d M N P) (CastConj.comp_left (kR73Step5_isCast d M N P) (CastConj.comp_left (kR73Step6_isCast d M N P) (CastConj.comp_left (kR73Step7_isCast d M N P) (CastConj.comp_left (kR73Step8_isCast d M N P) (CastConj.comp_left (kR73Step9_isCast d M N P) (CastConj.comp_left (kR73Step10_isCast d M N P) (CastConj.comp_left (kR73Step11_isCast d M N P) (CastConj.comp_left (kR73Step12_isCast d M N P) (CastConj.comp_left (kR73Step13_isCast d M N P) (CastConj.comp_left (kR73Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step20_isCast d M N P) (CastConj.comp_left (kR73Step19_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR72Step22_isCast d M N P) (CastConj.comp_left (kR73Step21_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR73Step25_isCast d M N P) (IsCast.comp (kR73Step26_isCast d M N P) (IsCast.comp (kR73Step27_isCast d M N P) (IsCast.comp (kR73Step28_isCast d M N P) (IsCast.comp (kR73Step29_isCast d M N P) (IsCast.comp (kR73Step30_isCast d M N P) (IsCast.comp (kR73Step31_isCast d M N P) (IsCast.comp (kR73Step32_isCast d M N P) (IsCast.comp (kR73Step33_isCast d M N P) (IsCast.comp (kR73Step34_isCast d M N P) (kR73Step35_isCast d M N P)))))))))))) (IsCast.comp (kR72Step26_isCast d M N P) (IsCast.comp (kR72Step27_isCast d M N P) (IsCast.comp (kR72Step28_isCast d M N P) (IsCast.comp (kR72Step29_isCast d M N P) (IsCast.comp (kR72Step30_isCast d M N P) (IsCast.comp (kR72Step31_isCast d M N P) (IsCast.comp (kR72Step32_isCast d M N P) (IsCast.comp (kR72Step33_isCast d M N P) (IsCast.comp (kR72Step34_isCast d M N P) (IsCast.comp (kR72Step35_isCast d M N P) (kR72Step36_isCast d M N P))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
