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
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep24` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL58` (κ of the word before) and `kL59` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep24` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep24 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL58Word15 d M N P = RcLSideALeaf.kL59Word14 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep24`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep24 d M N P).hom ≫ (RcLSideALeaf.kL59C d M N P).hom = (RcLSideALeaf.kL58C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep24 d M N P) := by
  simp only [kL58C, kL59C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL58C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep24 d M N P) (CastConj.cast_left (kL58Step1_isCast d M N P) (CastConj.cast_left (kL58Step2_isCast d M N P) (CastConj.comp_left (kL59Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL58Step4_isCast d M N P) (CastConj.comp_left (kL59Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL59Step7_isCast d M N P) (IsCast.comp (kL59Step8_isCast d M N P) (IsCast.comp (kL59Step9_isCast d M N P) (IsCast.comp (kL59Step10_isCast d M N P) (IsCast.comp (kL59Step11_isCast d M N P) (IsCast.comp (kL59Step12_isCast d M N P) (IsCast.comp (kL59Step13_isCast d M N P) (kL59Step14_isCast d M N P))))))))) (IsCast.comp (kL58Step8_isCast d M N P) (IsCast.comp (kL58Step9_isCast d M N P) (IsCast.comp (kL58Step10_isCast d M N P) (IsCast.comp (kL58Step11_isCast d M N P) (IsCast.comp (kL58Step12_isCast d M N P) (IsCast.comp (kL58Step13_isCast d M N P) (IsCast.comp (kL58Step14_isCast d M N P) (kL58Step15_isCast d M N P)))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
