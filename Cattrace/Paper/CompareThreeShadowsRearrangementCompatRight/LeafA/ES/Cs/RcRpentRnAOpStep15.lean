import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRpentRnAOpStep15` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR60` (κ of the word before) and `kR61` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcRpentRnAOpStep15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRpentRnAOpStep15 d M N P) := by
  unfold rcRpentRnAOpStep15
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRpentRnAOpStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR60Word39 d M N P = RcRSideALeaf.kR61Word38 d M N P := rfl

/-- **κ-square of the cast step `rcRpentRnAOpStep15`** (engine kind `top_past_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRpentRnAOpStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep15 d M N P).hom ≫ (RcRSideALeaf.kR61C d M N P).hom = (RcRSideALeaf.kR60C d M N P).hom ≫ eqToHom (castEnd_rcRpentRnAOpStep15 d M N P) := by
  simp only [kR60C, kR61C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR60C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRpentRnAOpStep15_isCast d M N P) (CastConj.cast_left (kR60Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step8_isCast d M N P) (CastConj.cast_left (kR60Step9_isCast d M N P) (CastConj.cast_left (kR60Step10_isCast d M N P) (CastConj.comp_left (kR61Step7_isCast d M N P) (CastConj.comp_left (kR61Step8_isCast d M N P) (CastConj.comp_left (kR61Step9_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step17_isCast d M N P) (CastConj.cast_left (kR60Step18_isCast d M N P) (CastConj.cast_left (kR60Step19_isCast d M N P) (CastConj.comp_left (kR61Step16_isCast d M N P) (CastConj.comp_left (kR61Step17_isCast d M N P) (CastConj.comp_left (kR61Step18_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step21_isCast d M N P) (CastConj.cast_left (kR60Step22_isCast d M N P) (CastConj.cast_left (kR60Step23_isCast d M N P) (CastConj.comp_left (kR61Step20_isCast d M N P) (CastConj.comp_left (kR61Step21_isCast d M N P) (CastConj.comp_left (kR61Step22_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step26_isCast d M N P) (CastConj.cast_left (kR60Step27_isCast d M N P) (CastConj.cast_left (kR60Step28_isCast d M N P) (CastConj.comp_left (kR61Step25_isCast d M N P) (CastConj.comp_left (kR61Step26_isCast d M N P) (CastConj.comp_left (kR61Step27_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step30_isCast d M N P) (CastConj.comp_left (kR61Step29_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step33_isCast d M N P) (CastConj.comp_left (kR61Step32_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step35_isCast d M N P) (CastConj.comp_left (kR61Step34_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR60Step37_isCast d M N P) (CastConj.comp_left (kR61Step36_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
