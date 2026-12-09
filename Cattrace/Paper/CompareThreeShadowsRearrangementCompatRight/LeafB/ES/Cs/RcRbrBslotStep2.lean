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
# rcR_sideB_leaf: the κ-square of the cast step `rcRbrBslotStep2` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR32` (κ of the word before) and `kR33` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrBslotStep2` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrBslotStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kR32Word15 d M N P = RcRSideBLeaf.kR33Word14 d M N P := rfl

/-- **κ-square of the cast step `rcRbrBslotStep2`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrBslotStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrBslotStep2 d M N P).hom ≫ (RcRSideBLeaf.kR33C d M N P).hom = (RcRSideBLeaf.kR32C d M N P).hom ≫ eqToHom (castEnd_rcRbrBslotStep2 d M N P) := by
  simp only [kR32C, kR33C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR32C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrBslotStep2 d M N P) (CastConj.cast_left (kR32Step1_isCast d M N P) (CastConj.cast_left (kR32Step2_isCast d M N P) (CastConj.cast_left (kR32Step3_isCast d M N P) (CastConj.cast_left (kR32Step4_isCast d M N P) (CastConj.comp_left (kR33Step1_isCast d M N P) (CastConj.comp_left (kR33Step2_isCast d M N P) (CastConj.comp_left (kR33Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR32Step11_isCast d M N P) (CastConj.cast_left (kR32Step12_isCast d M N P) (CastConj.cast_left (kR32Step13_isCast d M N P) (CastConj.comp_left (kR33Step10_isCast d M N P) (CastConj.comp_left (kR33Step11_isCast d M N P) (CastConj.comp_left (kR33Step12_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
