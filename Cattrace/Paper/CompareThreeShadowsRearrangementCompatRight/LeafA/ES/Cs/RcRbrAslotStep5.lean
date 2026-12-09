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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts1

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRbrAslotStep5` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL67` (κ of the word before) and `kL68` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.isCast_rcRbrAslotStep5` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts1): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRbrAslotStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL67Word16 d M N P = RcRSideALeaf.kL68Word15 d M N P := rfl

/-- **κ-square of the cast step `rcRbrAslotStep5`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRbrAslotStep5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep5 d M N P).hom ≫ (RcRSideALeaf.kL68C d M N P).hom = (RcRSideALeaf.kL67C d M N P).hom ≫ eqToHom (castEnd_rcRbrAslotStep5 d M N P) := by
  simp only [kL67C, kL68C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL67C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.isCast_rcRbrAslotStep5 d M N P) (CastConj.cast_left (kL67Step1_isCast d M N P) (CastConj.cast_left (kL67Step2_isCast d M N P) (CastConj.comp_left (kL68Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL67Step9_isCast d M N P) (CastConj.cast_left (kL67Step10_isCast d M N P) (CastConj.cast_left (kL67Step11_isCast d M N P) (CastConj.cast_left (kL67Step12_isCast d M N P) (CastConj.cast_left (kL67Step13_isCast d M N P) (CastConj.cast_left (kL67Step14_isCast d M N P) (CastConj.comp_left (kL68Step8_isCast d M N P) (CastConj.comp_left (kL68Step9_isCast d M N P) (CastConj.comp_left (kL68Step10_isCast d M N P) (CastConj.comp_left (kL68Step11_isCast d M N P) (CastConj.comp_left (kL68Step12_isCast d M N P) (CastConj.comp_left (kL68Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
