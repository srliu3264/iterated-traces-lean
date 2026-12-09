import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLbrAslotStep26` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL60` (κ of the word before) and `kL61` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **κ-square of the Σ step `rcLbrAslotStep26`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrAslotStep26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep26 d M N P).hom ≫ (RcLSideALeaf.kL61C d M N P).hom = (RcLSideALeaf.kL60C d M N P).hom := by
  simp only [kL60C, kL61C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL60C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL60Step2_isCast d M N P) (CastConj.comp_left (kL61Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL61Step5_isCast d M N P) (IsCast.comp (kL61Step6_isCast d M N P) (IsCast.comp (kL61Step7_isCast d M N P) (IsCast.comp (kL61Step8_isCast d M N P) (IsCast.comp (kL61Step9_isCast d M N P) (IsCast.comp (kL61Step10_isCast d M N P) (IsCast.comp (kL61Step11_isCast d M N P) (kL61Step12_isCast d M N P))))))))) (IsCast.comp (kL60Step6_isCast d M N P) (IsCast.comp (kL60Step7_isCast d M N P) (IsCast.comp (kL60Step8_isCast d M N P) (IsCast.comp (kL60Step9_isCast d M N P) (IsCast.comp (kL60Step10_isCast d M N P) (IsCast.comp (kL60Step11_isCast d M N P) (IsCast.comp (kL60Step12_isCast d M N P) (kL60Step13_isCast d M N P)))))))))))))
  · exact CastConj.refl _


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
