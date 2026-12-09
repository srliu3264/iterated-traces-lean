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
# rcR_sideA_leaf: the κ-square of the cast step `rcRpentRnAOpStep29` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR74` (κ of the word before) and `kR75` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcRpentRnAOpStep29_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRpentRnAOpStep29 d M N P) := by
  unfold rcRpentRnAOpStep29
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRpentRnAOpStep29 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR74Word35 d M N P = RcRSideALeaf.kR75Word34 d M N P := rfl

/-- **κ-square of the cast step `rcRpentRnAOpStep29`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRpentRnAOpStep29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnAOpStep29 d M N P).hom ≫ (RcRSideALeaf.kR75C d M N P).hom = (RcRSideALeaf.kR74C d M N P).hom ≫ eqToHom (castEnd_rcRpentRnAOpStep29 d M N P) := by
  simp only [kR74C, kR75C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR74C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRpentRnAOpStep29_isCast d M N P) (CastConj.cast_left (kR74Step1_isCast d M N P) (CastConj.cast_left (kR74Step2_isCast d M N P) (CastConj.cast_left (kR74Step3_isCast d M N P) (CastConj.comp_left (kR75Step1_isCast d M N P) (CastConj.comp_left (kR75Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step10_isCast d M N P) (CastConj.cast_left (kR74Step11_isCast d M N P) (CastConj.cast_left (kR74Step12_isCast d M N P) (CastConj.comp_left (kR75Step9_isCast d M N P) (CastConj.comp_left (kR75Step10_isCast d M N P) (CastConj.comp_left (kR75Step11_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step15_isCast d M N P) (CastConj.cast_left (kR74Step16_isCast d M N P) (CastConj.cast_left (kR74Step17_isCast d M N P) (CastConj.comp_left (kR75Step14_isCast d M N P) (CastConj.comp_left (kR75Step15_isCast d M N P) (CastConj.comp_left (kR75Step16_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step21_isCast d M N P) (CastConj.cast_left (kR74Step22_isCast d M N P) (CastConj.cast_left (kR74Step23_isCast d M N P) (CastConj.comp_left (kR75Step20_isCast d M N P) (CastConj.comp_left (kR75Step21_isCast d M N P) (CastConj.comp_left (kR75Step22_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step25_isCast d M N P) (CastConj.comp_left (kR75Step24_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step27_isCast d M N P) (CastConj.comp_left (kR75Step26_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step29_isCast d M N P) (CastConj.cast_left (kR74Step30_isCast d M N P) (CastConj.cast_left (kR74Step31_isCast d M N P) (CastConj.cast_left (kR74Step32_isCast d M N P) (CastConj.comp_left (kR75Step28_isCast d M N P) (CastConj.comp_left (kR75Step29_isCast d M N P) (CastConj.comp_left (kR75Step30_isCast d M N P) (CastConj.comp_left (kR75Step31_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR74Step34_isCast d M N P) (CastConj.comp_left (kR75Step33_isCast d M N P) (CastConj.refl _)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
