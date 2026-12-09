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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLbrAslotStep1` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL35` (κ of the word before) and `kL36` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/-- **κ-square of the Σ step `rcLbrAslotStep1`** (engine kind `whole`): the step followed by κ(w') is κ(w). -/
@[reassoc]
theorem kapSq_rcLbrAslotStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep1 d M N P).hom ≫ (RcLSideALeaf.kL36C d M N P).hom = (RcLSideALeaf.kL35C d M N P).hom := by
  simp only [kL35C, kL36C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL35C d M N P).hom) ?_ ?_
  · exact CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL35Step2_isCast d M N P) (CastConj.comp_left (kL36Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL35Step6_isCast d M N P) (CastConj.cast_left (kL35Step7_isCast d M N P) (CastConj.cast_left (kL35Step8_isCast d M N P) (CastConj.cast_left (kL35Step9_isCast d M N P) (CastConj.comp_left (kL36Step5_isCast d M N P) (CastConj.comp_left (kL36Step6_isCast d M N P) (CastConj.comp_left (kL36Step7_isCast d M N P) (CastConj.comp_left (kL36Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL35Step14_isCast d M N P) (CastConj.comp_left (kL36Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL35Step16_isCast d M N P) (CastConj.comp_left (kL36Step15_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL36Step19_isCast d M N P) (IsCast.comp (kL36Step20_isCast d M N P) (IsCast.comp (kL36Step21_isCast d M N P) (IsCast.comp (kL36Step22_isCast d M N P) (kL36Step23_isCast d M N P)))))) (IsCast.comp (kL35Step20_isCast d M N P) (IsCast.comp (kL35Step21_isCast d M N P) (IsCast.comp (kL35Step22_isCast d M N P) (IsCast.comp (kL35Step23_isCast d M N P) (kL35Step24_isCast d M N P))))))))))))))))))))))))))))))
  · exact CastConj.refl _


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
