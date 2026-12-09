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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts3

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRbrApentStep10` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR121` (κ of the word before) and `kR122` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrApentStep10` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts3): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrApentStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kR121Word4 d M N P = RcRSideALeaf.kR122Word3 d M N P := rfl

/-- **κ-square of the cast step `rcRbrApentStep10`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrApentStep10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrApentStep10 d M N P).hom ≫ (RcRSideALeaf.kR122C d M N P).hom = (RcRSideALeaf.kR121C d M N P).hom ≫ eqToHom (castEnd_rcRbrApentStep10 d M N P) := by
  simp only [kR121C, kR122C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR121C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrApentStep10 d M N P) (CastConj.cast_left (kR121Step1_isCast d M N P) (CastConj.cast_left (kR121Step2_isCast d M N P) (CastConj.cast_left (kR121Step3_isCast d M N P) (CastConj.comp_left (kR122Step1_isCast d M N P) (CastConj.comp_left (kR122Step2_isCast d M N P) (CastConj.refl _))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
