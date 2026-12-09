import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep21` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR92` (κ of the word before) and `kR93` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep21` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep21 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR92Word18 d M N P = RcLSideBLeaf.kR93Word17 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep21`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep21 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep21 d M N P).hom ≫ (RcLSideBLeaf.kR93C d M N P).hom = (RcLSideBLeaf.kR92C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep21 d M N P) := by
  simp only [kR92C, kR93C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR92C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep21 d M N P) (CastConj.cast_left (kR92Step1_isCast d M N P) (CastConj.cast_left (kR92Step2_isCast d M N P) (CastConj.comp_left (kR93Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR92Step4_isCast d M N P) (CastConj.comp_left (kR93Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR93Step7_isCast d M N P) (IsCast.comp (kR93Step8_isCast d M N P) (IsCast.comp (kR93Step9_isCast d M N P) (IsCast.comp (kR93Step10_isCast d M N P) (IsCast.comp (kR93Step11_isCast d M N P) (IsCast.comp (kR93Step12_isCast d M N P) (IsCast.comp (kR93Step13_isCast d M N P) (IsCast.comp (kR93Step14_isCast d M N P) (IsCast.comp (kR93Step15_isCast d M N P) (IsCast.comp (kR93Step16_isCast d M N P) (kR93Step17_isCast d M N P)))))))))))) (IsCast.comp (kR92Step8_isCast d M N P) (IsCast.comp (kR92Step9_isCast d M N P) (IsCast.comp (kR92Step10_isCast d M N P) (IsCast.comp (kR92Step11_isCast d M N P) (IsCast.comp (kR92Step12_isCast d M N P) (IsCast.comp (kR92Step13_isCast d M N P) (IsCast.comp (kR92Step14_isCast d M N P) (IsCast.comp (kR92Step15_isCast d M N P) (IsCast.comp (kR92Step16_isCast d M N P) (IsCast.comp (kR92Step17_isCast d M N P) (kR92Step18_isCast d M N P))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
