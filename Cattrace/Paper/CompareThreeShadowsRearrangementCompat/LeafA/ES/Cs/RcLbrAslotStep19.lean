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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts1

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep19` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL53` (κ of the word before) and `kL54` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep19` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts1): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL53Word20 d M N P = RcLSideALeaf.kL54Word19 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep19`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep19 d M N P).hom ≫ (RcLSideALeaf.kL54C d M N P).hom = (RcLSideALeaf.kL53C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep19 d M N P) := by
  simp only [kL53C, kL54C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL53C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep19 d M N P) (CastConj.cast_left (kL53Step1_isCast d M N P) (CastConj.cast_left (kL53Step2_isCast d M N P) (CastConj.cast_left (kL53Step3_isCast d M N P) (CastConj.cast_left (kL53Step4_isCast d M N P) (CastConj.cast_left (kL53Step5_isCast d M N P) (CastConj.cast_left (kL53Step6_isCast d M N P) (CastConj.cast_left (kL53Step7_isCast d M N P) (CastConj.comp_left (kL54Step1_isCast d M N P) (CastConj.comp_left (kL54Step2_isCast d M N P) (CastConj.comp_left (kL54Step3_isCast d M N P) (CastConj.comp_left (kL54Step4_isCast d M N P) (CastConj.comp_left (kL54Step5_isCast d M N P) (CastConj.comp_left (kL54Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL53Step9_isCast d M N P) (CastConj.comp_left (kL54Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL54Step12_isCast d M N P) (IsCast.comp (kL54Step13_isCast d M N P) (IsCast.comp (kL54Step14_isCast d M N P) (IsCast.comp (kL54Step15_isCast d M N P) (IsCast.comp (kL54Step16_isCast d M N P) (IsCast.comp (kL54Step17_isCast d M N P) (IsCast.comp (kL54Step18_isCast d M N P) (kL54Step19_isCast d M N P))))))))) (IsCast.comp (kL53Step13_isCast d M N P) (IsCast.comp (kL53Step14_isCast d M N P) (IsCast.comp (kL53Step15_isCast d M N P) (IsCast.comp (kL53Step16_isCast d M N P) (IsCast.comp (kL53Step17_isCast d M N P) (IsCast.comp (kL53Step18_isCast d M N P) (IsCast.comp (kL53Step19_isCast d M N P) (kL53Step20_isCast d M N P)))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
