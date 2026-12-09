import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts6
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P33
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2

/-!
# rcR_sideB_leaf: the κ-square of the cast step `rcRbrBslotStep12` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR42` (κ of the word before) and `kR43` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrBslotStep12` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrBslotStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kR42Word5 d M N P = RcRSideBLeaf.kR43Word4 d M N P := rfl

/-- **κ-square of the cast step `rcRbrBslotStep12`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrBslotStep12 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrBslotStep12 d M N P).hom ≫ (RcRSideBLeaf.kR43C d M N P).hom = (RcRSideBLeaf.kR42C d M N P).hom ≫ eqToHom (castEnd_rcRbrBslotStep12 d M N P) := by
  simp only [kR42C, kR43C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR42C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrBslotStep12 d M N P) (CastConj.cast_left (kR42Step1_isCast d M N P) (CastConj.cast_left (kR42Step2_isCast d M N P) (CastConj.cast_left (kR42Step3_isCast d M N P) (CastConj.comp_left (kR43Step1_isCast d M N P) (CastConj.comp_left (kR43Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
