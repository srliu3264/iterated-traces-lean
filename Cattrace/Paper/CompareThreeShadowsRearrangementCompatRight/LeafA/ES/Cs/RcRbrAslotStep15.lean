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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P58
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts1

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRbrAslotStep15` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL77` (κ of the word before) and `kL78` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrAslotStep15` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts1): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrAslotStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL77Word10 d M N P = RcRSideALeaf.kL78Word9 d M N P := rfl

/-- **κ-square of the cast step `rcRbrAslotStep15`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrAslotStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep15 d M N P).hom ≫ (RcRSideALeaf.kL78C d M N P).hom = (RcRSideALeaf.kL77C d M N P).hom ≫ eqToHom (castEnd_rcRbrAslotStep15 d M N P) := by
  simp only [kL77C, kL78C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL77C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrAslotStep15 d M N P) (CastConj.cast_left (kL77Step1_isCast d M N P) (CastConj.cast_left (kL77Step2_isCast d M N P) (CastConj.cast_left (kL77Step3_isCast d M N P) (CastConj.cast_left (kL77Step4_isCast d M N P) (CastConj.cast_left (kL77Step5_isCast d M N P) (CastConj.cast_left (kL77Step6_isCast d M N P) (CastConj.cast_left (kL77Step7_isCast d M N P) (CastConj.cast_left (kL77Step8_isCast d M N P) (CastConj.comp_left (kL78Step1_isCast d M N P) (CastConj.comp_left (kL78Step2_isCast d M N P) (CastConj.comp_left (kL78Step3_isCast d M N P) (CastConj.comp_left (kL78Step4_isCast d M N P) (CastConj.comp_left (kL78Step5_isCast d M N P) (CastConj.comp_left (kL78Step6_isCast d M N P) (CastConj.comp_left (kL78Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
