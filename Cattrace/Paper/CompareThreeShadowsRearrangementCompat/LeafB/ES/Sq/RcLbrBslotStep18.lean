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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep18` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR89` (κ of the word before) and `kR90` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrBslotStep18`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep18 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep18 d M N P).hom ≫ (RcLSideBLeaf.kR90C d M N P).hom = (RcLSideBLeaf.kR89C d M N P).hom := by
  simp only [kR89C, kR90C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR89C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR89Step3_isCast d M N P) (CastConj.comp_left (kR90Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR89Step5_isCast d M N P) (CastConj.comp_left (kR90Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR90Step8_isCast d M N P) (IsCast.comp (kR90Step9_isCast d M N P) (IsCast.comp (kR90Step10_isCast d M N P) (IsCast.comp (kR90Step11_isCast d M N P) (IsCast.comp (kR90Step12_isCast d M N P) (IsCast.comp (kR90Step13_isCast d M N P) (IsCast.comp (kR90Step14_isCast d M N P) (IsCast.comp (kR90Step15_isCast d M N P) (IsCast.comp (kR90Step16_isCast d M N P) (IsCast.comp (kR90Step17_isCast d M N P) (kR90Step18_isCast d M N P)))))))))))) (IsCast.comp (kR89Step9_isCast d M N P) (IsCast.comp (kR89Step10_isCast d M N P) (IsCast.comp (kR89Step11_isCast d M N P) (IsCast.comp (kR89Step12_isCast d M N P) (IsCast.comp (kR89Step13_isCast d M N P) (IsCast.comp (kR89Step14_isCast d M N P) (IsCast.comp (kR89Step15_isCast d M N P) (IsCast.comp (kR89Step16_isCast d M N P) (IsCast.comp (kR89Step17_isCast d M N P) (IsCast.comp (kR89Step18_isCast d M N P) (kR89Step19_isCast d M N P))))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
