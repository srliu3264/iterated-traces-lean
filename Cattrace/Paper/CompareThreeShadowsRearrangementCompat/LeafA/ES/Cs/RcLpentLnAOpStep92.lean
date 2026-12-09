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
# rcL_sideA_leaf: the κ-square of the cast step `rcLpentLnAOpStep92` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR137` (κ of the word before) and `kR138` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLpentLnAOpStep92_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLpentLnAOpStep92 d M N P) := by
  unfold rcLpentLnAOpStep92
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLpentLnAOpStep92 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR137Word8 d M N P = RcLSideALeaf.kR138Word9 d M N P := rfl

/-- **κ-square of the cast step `rcLpentLnAOpStep92`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLpentLnAOpStep92 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep92 d M N P).hom ≫ (RcLSideALeaf.kR138C d M N P).hom = (RcLSideALeaf.kR137C d M N P).hom ≫ eqToHom (castEnd_rcLpentLnAOpStep92 d M N P) := by
  simp only [kR137C, kR138C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR137C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLpentLnAOpStep92_isCast d M N P) (CastConj.comp_left (kR138Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR137Step2_isCast d M N P) (CastConj.cast_left (kR137Step3_isCast d M N P) (CastConj.cast_left (kR137Step4_isCast d M N P) (CastConj.cast_left (kR137Step5_isCast d M N P) (CastConj.cast_left (kR137Step6_isCast d M N P) (CastConj.comp_left (kR138Step3_isCast d M N P) (CastConj.comp_left (kR138Step4_isCast d M N P) (CastConj.comp_left (kR138Step5_isCast d M N P) (CastConj.comp_left (kR138Step6_isCast d M N P) (CastConj.comp_left (kR138Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
