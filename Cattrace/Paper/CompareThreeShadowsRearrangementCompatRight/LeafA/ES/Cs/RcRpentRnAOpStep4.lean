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
# rcR_sideA_leaf: the κ-square of the cast step `rcRpentRnAOpStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR49` (κ of the word before) and `kR50` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcRpentRnAOpStep4_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRpentRnAOpStep4 d M N P) := by
  unfold rcRpentRnAOpStep4
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRpentRnAOpStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR49Word34 d M N P = RcRSideALeaf.kR50Word33 d M N P := rfl

/-- **κ-square of the cast step `rcRpentRnAOpStep4`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRpentRnAOpStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep4 d M N P).hom ≫ (RcRSideALeaf.kR50C d M N P).hom = (RcRSideALeaf.kR49C d M N P).hom ≫ eqToHom (castEnd_rcRpentRnAOpStep4 d M N P) := by
  simp only [kR49C, kR50C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR49C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRpentRnAOpStep4_isCast d M N P) (CastConj.cast_left (kR49Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR49Step7_isCast d M N P) (CastConj.comp_left (kR50Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR49Step25_isCast d M N P) (CastConj.comp_left (kR50Step24_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR49Step28_isCast d M N P) (CastConj.comp_left (kR50Step27_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR49Step30_isCast d M N P) (CastConj.comp_left (kR50Step29_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR49Step32_isCast d M N P) (CastConj.comp_left (kR50Step31_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
