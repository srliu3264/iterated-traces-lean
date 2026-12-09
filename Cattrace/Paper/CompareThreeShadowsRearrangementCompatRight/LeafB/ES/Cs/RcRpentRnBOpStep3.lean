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

/-!
# rcR_sideB_leaf: the κ-square of the cast step `rcRpentRnBOpStep3` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL3` (κ of the word before) and `kL4` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcRpentRnBOpStep3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRpentRnBOpStep3 d M N P) := by
  unfold rcRpentRnBOpStep3
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRpentRnBOpStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideBLeaf.kL3Word19 d M N P = RcRSideBLeaf.kL4Word18 d M N P := rfl

/-- **κ-square of the cast step `rcRpentRnBOpStep3`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRpentRnBOpStep3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRpentRnBOpStep3 d M N P).hom ≫ (RcRSideBLeaf.kL4C d M N P).hom = (RcRSideBLeaf.kL3C d M N P).hom ≫ eqToHom (castEnd_rcRpentRnBOpStep3 d M N P) := by
  simp only [kL3C, kL4C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL3C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRpentRnBOpStep3_isCast d M N P) (CastConj.cast_left (kL3Step1_isCast d M N P) (CastConj.cast_left (kL3Step2_isCast d M N P) (CastConj.comp_left (kL4Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL3Step16_isCast d M N P) (CastConj.cast_left (kL3Step17_isCast d M N P) (CastConj.cast_left (kL3Step18_isCast d M N P) (CastConj.comp_left (kL4Step15_isCast d M N P) (CastConj.comp_left (kL4Step16_isCast d M N P) (CastConj.comp_left (kL4Step17_isCast d M N P) (CastConj.refl _)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
