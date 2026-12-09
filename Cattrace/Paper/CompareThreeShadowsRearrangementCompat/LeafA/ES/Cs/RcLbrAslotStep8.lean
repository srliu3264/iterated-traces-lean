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
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep8` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL42` (κ of the word before) and `kL43` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep8` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts1): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL42Word17 d M N P = RcLSideALeaf.kL43Word16 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep8`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep8 d M N P).hom ≫ (RcLSideALeaf.kL43C d M N P).hom = (RcLSideALeaf.kL42C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep8 d M N P) := by
  simp only [kL42C, kL43C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL42C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep8 d M N P) (CastConj.cast_left (kL42Step1_isCast d M N P) (CastConj.cast_left (kL42Step2_isCast d M N P) (CastConj.comp_left (kL43Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL42Step7_isCast d M N P) (CastConj.comp_left (kL43Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL42Step9_isCast d M N P) (CastConj.comp_left (kL43Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL43Step12_isCast d M N P) (IsCast.comp (kL43Step13_isCast d M N P) (IsCast.comp (kL43Step14_isCast d M N P) (IsCast.comp (kL43Step15_isCast d M N P) (kL43Step16_isCast d M N P)))))) (IsCast.comp (kL42Step13_isCast d M N P) (IsCast.comp (kL42Step14_isCast d M N P) (IsCast.comp (kL42Step15_isCast d M N P) (IsCast.comp (kL42Step16_isCast d M N P) (kL42Step17_isCast d M N P))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
