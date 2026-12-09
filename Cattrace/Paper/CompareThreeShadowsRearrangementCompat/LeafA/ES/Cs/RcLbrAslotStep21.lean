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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep21` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL55` (κ of the word before) and `kL56` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep21` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep21 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL55Word18 d M N P = RcLSideALeaf.kL56Word17 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep21`** (engine kind `box_across_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep21 d M N P).hom ≫ (RcLSideALeaf.kL56C d M N P).hom = (RcLSideALeaf.kL55C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep21 d M N P) := by
  simp only [kL55C, kL56C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL55C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep21 d M N P) (CastConj.cast_left (kL55Step1_isCast d M N P) (CastConj.cast_left (kL55Step2_isCast d M N P) (CastConj.cast_left (kL55Step3_isCast d M N P) (CastConj.cast_left (kL55Step4_isCast d M N P) (CastConj.cast_left (kL55Step5_isCast d M N P) (CastConj.comp_left (kL56Step1_isCast d M N P) (CastConj.comp_left (kL56Step2_isCast d M N P) (CastConj.comp_left (kL56Step3_isCast d M N P) (CastConj.comp_left (kL56Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL55Step7_isCast d M N P) (CastConj.comp_left (kL56Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL56Step10_isCast d M N P) (IsCast.comp (kL56Step11_isCast d M N P) (IsCast.comp (kL56Step12_isCast d M N P) (IsCast.comp (kL56Step13_isCast d M N P) (IsCast.comp (kL56Step14_isCast d M N P) (IsCast.comp (kL56Step15_isCast d M N P) (IsCast.comp (kL56Step16_isCast d M N P) (kL56Step17_isCast d M N P))))))))) (IsCast.comp (kL55Step11_isCast d M N P) (IsCast.comp (kL55Step12_isCast d M N P) (IsCast.comp (kL55Step13_isCast d M N P) (IsCast.comp (kL55Step14_isCast d M N P) (IsCast.comp (kL55Step15_isCast d M N P) (IsCast.comp (kL55Step16_isCast d M N P) (IsCast.comp (kL55Step17_isCast d M N P) (kL55Step18_isCast d M N P)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
