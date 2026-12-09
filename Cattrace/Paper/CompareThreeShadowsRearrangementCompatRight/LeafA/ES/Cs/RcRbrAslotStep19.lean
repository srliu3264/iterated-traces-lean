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
# rcR_sideA_leaf: the κ-square of the cast step `rcRbrAslotStep19` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL81` (κ of the word before) and `kL82` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrAslotStep19` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts1): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrAslotStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL81Word6 d M N P = RcRSideALeaf.kL82Word5 d M N P := rfl

/-- **κ-square of the cast step `rcRbrAslotStep19`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrAslotStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep19 d M N P).hom ≫ (RcRSideALeaf.kL82C d M N P).hom = (RcRSideALeaf.kL81C d M N P).hom ≫ eqToHom (castEnd_rcRbrAslotStep19 d M N P) := by
  simp only [kL81C, kL82C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL81C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrAslotStep19 d M N P) (CastConj.cast_left (kL81Step1_isCast d M N P) (CastConj.cast_left (kL81Step2_isCast d M N P) (CastConj.cast_left (kL81Step3_isCast d M N P) (CastConj.cast_left (kL81Step4_isCast d M N P) (CastConj.comp_left (kL82Step1_isCast d M N P) (CastConj.comp_left (kL82Step2_isCast d M N P) (CastConj.comp_left (kL82Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
