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
# rcR_sideA_leaf: the κ-square of the cast step `rcRpentRnAOpStep14` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR59` (κ of the word before) and `kR60` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcRpentRnAOpStep14_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRpentRnAOpStep14 d M N P) := by
  unfold rcRpentRnAOpStep14
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRpentRnAOpStep14 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR59Word40 d M N P = RcRSideALeaf.kR60Word39 d M N P := rfl

/-- **κ-square of the cast step `rcRpentRnAOpStep14`** (engine kind `top_past_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRpentRnAOpStep14 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep14 d M N P).hom ≫ (RcRSideALeaf.kR60C d M N P).hom = (RcRSideALeaf.kR59C d M N P).hom ≫ eqToHom (castEnd_rcRpentRnAOpStep14 d M N P) := by
  simp only [kR59C, kR60C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR59C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRpentRnAOpStep14_isCast d M N P) (CastConj.cast_left (kR59Step1_isCast d M N P) (CastConj.cast_left (kR59Step2_isCast d M N P) (CastConj.comp_left (kR60Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step9_isCast d M N P) (CastConj.cast_left (kR59Step10_isCast d M N P) (CastConj.cast_left (kR59Step11_isCast d M N P) (CastConj.comp_left (kR60Step8_isCast d M N P) (CastConj.comp_left (kR60Step9_isCast d M N P) (CastConj.comp_left (kR60Step10_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step18_isCast d M N P) (CastConj.cast_left (kR59Step19_isCast d M N P) (CastConj.cast_left (kR59Step20_isCast d M N P) (CastConj.comp_left (kR60Step17_isCast d M N P) (CastConj.comp_left (kR60Step18_isCast d M N P) (CastConj.comp_left (kR60Step19_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step22_isCast d M N P) (CastConj.cast_left (kR59Step23_isCast d M N P) (CastConj.cast_left (kR59Step24_isCast d M N P) (CastConj.comp_left (kR60Step21_isCast d M N P) (CastConj.comp_left (kR60Step22_isCast d M N P) (CastConj.comp_left (kR60Step23_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step27_isCast d M N P) (CastConj.cast_left (kR59Step28_isCast d M N P) (CastConj.cast_left (kR59Step29_isCast d M N P) (CastConj.comp_left (kR60Step26_isCast d M N P) (CastConj.comp_left (kR60Step27_isCast d M N P) (CastConj.comp_left (kR60Step28_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step31_isCast d M N P) (CastConj.comp_left (kR60Step30_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step34_isCast d M N P) (CastConj.comp_left (kR60Step33_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step36_isCast d M N P) (CastConj.comp_left (kR60Step35_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR59Step38_isCast d M N P) (CastConj.comp_left (kR60Step37_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
