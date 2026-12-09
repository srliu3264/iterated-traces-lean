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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep36` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR81` (κ of the word before) and `kR82` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLpentLnAOpStep36_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep36 d M N P) := by
  unfold rcLpentLnAOpStep36
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR81Word14 d M N P = RcLSideALeaf.kR82Word13 d M N P := rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep36`** (engine kind `top_past_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep36 d M N P).hom ≫ (RcLSideALeaf.kR82C d M N P).hom = (RcLSideALeaf.kR81C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep36 d M N P) := by
  simp only [kR81C, kR82C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR81C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep36_isCast d M N P) (CastConj.cast_left (kR81Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR81Step3_isCast d M N P) (CastConj.cast_left (kR81Step4_isCast d M N P) (CastConj.comp_left (kR82Step2_isCast d M N P) (CastConj.comp_left (kR82Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR81Step8_isCast d M N P) (CastConj.comp_left (kR82Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR82Step10_isCast d M N P) (IsCast.comp (kR82Step11_isCast d M N P) (IsCast.comp (kR82Step12_isCast d M N P) (kR82Step13_isCast d M N P))))) (IsCast.comp (kR81Step11_isCast d M N P) (IsCast.comp (kR81Step12_isCast d M N P) (IsCast.comp (kR81Step13_isCast d M N P) (kR81Step14_isCast d M N P)))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
