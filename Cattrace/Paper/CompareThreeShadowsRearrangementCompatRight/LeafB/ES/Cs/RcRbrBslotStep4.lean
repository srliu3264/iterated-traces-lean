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
# rcR_sideB_leaf: the κ-square of the cast step `rcRbrBslotStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR34` (κ of the word before) and `kR35` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrBslotStep4` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrBslotStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kR34Word13 d M N P = RcRSideBLeaf.kR35Word12 d M N P := rfl

/-- **κ-square of the cast step `rcRbrBslotStep4`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrBslotStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrBslotStep4 d M N P).hom ≫ (RcRSideBLeaf.kR35C d M N P).hom = (RcRSideBLeaf.kR34C d M N P).hom ≫ eqToHom (castEnd_rcRbrBslotStep4 d M N P) := by
  simp only [kR34C, kR35C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR34C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrBslotStep4 d M N P) (CastConj.cast_left (kR34Step1_isCast d M N P) (CastConj.cast_left (kR34Step2_isCast d M N P) (CastConj.comp_left (kR35Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR34Step9_isCast d M N P) (CastConj.cast_left (kR34Step10_isCast d M N P) (CastConj.cast_left (kR34Step11_isCast d M N P) (CastConj.comp_left (kR35Step8_isCast d M N P) (CastConj.comp_left (kR35Step9_isCast d M N P) (CastConj.comp_left (kR35Step10_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
