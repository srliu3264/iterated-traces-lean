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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq5

/-!
# rcR_sideB_leaf: the κ-square of the cast step `rcRg1rBOpStep29` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR28` (κ of the word before) and `kR29` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.rcR_cjB_isCast_step29` (Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rBSq5): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRg1rBOpStep29 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kR28Word17 d M N P = RcRSideBLeaf.kR29Word16 d M N P := rfl

/-- **κ-square of the cast step `rcRg1rBOpStep29`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRg1rBOpStep29 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rBOpStep29 d M N P).hom ≫ (RcRSideBLeaf.kR29C d M N P).hom = (RcRSideBLeaf.kR28C d M N P).hom ≫ eqToHom (castEnd_rcRg1rBOpStep29 d M N P) := by
  simp only [kR28C, kR29C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR28C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.rcR_cjB_isCast_step29 d M N P) (CastConj.cast_left (kR28Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR28Step3_isCast d M N P) (CastConj.cast_left (kR28Step4_isCast d M N P) (CastConj.cast_left (kR28Step5_isCast d M N P) (CastConj.cast_left (kR28Step6_isCast d M N P) (CastConj.comp_left (kR29Step2_isCast d M N P) (CastConj.comp_left (kR29Step3_isCast d M N P) (CastConj.comp_left (kR29Step4_isCast d M N P) (CastConj.comp_left (kR29Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR28Step13_isCast d M N P) (CastConj.cast_left (kR28Step14_isCast d M N P) (CastConj.cast_left (kR28Step15_isCast d M N P) (CastConj.comp_left (kR29Step12_isCast d M N P) (CastConj.comp_left (kR29Step13_isCast d M N P) (CastConj.comp_left (kR29Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
