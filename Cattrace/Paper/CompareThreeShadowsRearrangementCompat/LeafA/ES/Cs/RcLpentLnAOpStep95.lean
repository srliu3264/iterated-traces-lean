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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep95` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR140` (κ of the word before) and `kR141` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep95_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep95 d M N P) := by
  unfold rcLpentLnAOpStep95
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep95 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR140Word9 d M N P = RcLSideALeaf.kR141Word10 d M N P := rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep95`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep95 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep95 d M N P).hom ≫ (RcLSideALeaf.kR141C d M N P).hom = (RcLSideALeaf.kR140C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep95 d M N P) := by
  simp only [kR140C, kR141C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR140C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep95_isCast d M N P) (CastConj.cast_left (kR140Step1_isCast d M N P) (CastConj.comp_left (kR141Step1_isCast d M N P) (CastConj.comp_left (kR141Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR140Step3_isCast d M N P) (CastConj.cast_left (kR140Step4_isCast d M N P) (CastConj.cast_left (kR140Step5_isCast d M N P) (CastConj.cast_left (kR140Step6_isCast d M N P) (CastConj.cast_left (kR140Step7_isCast d M N P) (CastConj.comp_left (kR141Step4_isCast d M N P) (CastConj.comp_left (kR141Step5_isCast d M N P) (CastConj.comp_left (kR141Step6_isCast d M N P) (CastConj.comp_left (kR141Step7_isCast d M N P) (CastConj.comp_left (kR141Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
