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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLbrBslotStep32` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR103` (κ of the word before) and `kR104` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrBslotStep32`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrBslotStep32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep32 d M N P).hom ≫ (RcLSideBLeaf.kR104C d M N P).hom = (RcLSideBLeaf.kR103C d M N P).hom := by
  simp only [kR103C, kR104C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR103C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR103Step2_isCast d M N P) (CastConj.comp_left (kR104Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR104Step5_isCast d M N P) (IsCast.comp (kR104Step6_isCast d M N P) (IsCast.comp (kR104Step7_isCast d M N P) (IsCast.comp (kR104Step8_isCast d M N P) (IsCast.comp (kR104Step9_isCast d M N P) (IsCast.comp (kR104Step10_isCast d M N P) (IsCast.comp (kR104Step11_isCast d M N P) (IsCast.comp (kR104Step12_isCast d M N P) (IsCast.comp (kR104Step13_isCast d M N P) (IsCast.comp (kR104Step14_isCast d M N P) (IsCast.comp (kR104Step15_isCast d M N P) (IsCast.comp (kR104Step16_isCast d M N P) (IsCast.comp (kR104Step17_isCast d M N P) (kR104Step18_isCast d M N P))))))))))))))) (IsCast.comp (kR103Step6_isCast d M N P) (IsCast.comp (kR103Step7_isCast d M N P) (IsCast.comp (kR103Step8_isCast d M N P) (IsCast.comp (kR103Step9_isCast d M N P) (IsCast.comp (kR103Step10_isCast d M N P) (IsCast.comp (kR103Step11_isCast d M N P) (IsCast.comp (kR103Step12_isCast d M N P) (IsCast.comp (kR103Step13_isCast d M N P) (IsCast.comp (kR103Step14_isCast d M N P) (IsCast.comp (kR103Step15_isCast d M N P) (IsCast.comp (kR103Step16_isCast d M N P) (IsCast.comp (kR103Step17_isCast d M N P) (IsCast.comp (kR103Step18_isCast d M N P) (kR103Step19_isCast d M N P)))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
