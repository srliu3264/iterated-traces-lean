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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep7` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR78` (κ of the word before) and `kR79` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep7` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR78Word30 d M N P = RcLSideBLeaf.kR79Word29 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep7`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep7 d M N P).hom ≫ (RcLSideBLeaf.kR79C d M N P).hom = (RcLSideBLeaf.kR78C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep7 d M N P) := by
  simp only [kR78C, kR79C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR78C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep7 d M N P) (CastConj.cast_left (kR78Step1_isCast d M N P) (CastConj.cast_left (kR78Step2_isCast d M N P) (CastConj.cast_left (kR78Step3_isCast d M N P) (CastConj.cast_left (kR78Step4_isCast d M N P) (CastConj.cast_left (kR78Step5_isCast d M N P) (CastConj.cast_left (kR78Step6_isCast d M N P) (CastConj.cast_left (kR78Step7_isCast d M N P) (CastConj.cast_left (kR78Step8_isCast d M N P) (CastConj.cast_left (kR78Step9_isCast d M N P) (CastConj.comp_left (kR79Step1_isCast d M N P) (CastConj.comp_left (kR79Step2_isCast d M N P) (CastConj.comp_left (kR79Step3_isCast d M N P) (CastConj.comp_left (kR79Step4_isCast d M N P) (CastConj.comp_left (kR79Step5_isCast d M N P) (CastConj.comp_left (kR79Step6_isCast d M N P) (CastConj.comp_left (kR79Step7_isCast d M N P) (CastConj.comp_left (kR79Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR78Step14_isCast d M N P) (CastConj.comp_left (kR79Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR78Step16_isCast d M N P) (CastConj.comp_left (kR79Step15_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR79Step19_isCast d M N P) (IsCast.comp (kR79Step20_isCast d M N P) (IsCast.comp (kR79Step21_isCast d M N P) (IsCast.comp (kR79Step22_isCast d M N P) (IsCast.comp (kR79Step23_isCast d M N P) (IsCast.comp (kR79Step24_isCast d M N P) (IsCast.comp (kR79Step25_isCast d M N P) (IsCast.comp (kR79Step26_isCast d M N P) (IsCast.comp (kR79Step27_isCast d M N P) (IsCast.comp (kR79Step28_isCast d M N P) (kR79Step29_isCast d M N P)))))))))))) (IsCast.comp (kR78Step20_isCast d M N P) (IsCast.comp (kR78Step21_isCast d M N P) (IsCast.comp (kR78Step22_isCast d M N P) (IsCast.comp (kR78Step23_isCast d M N P) (IsCast.comp (kR78Step24_isCast d M N P) (IsCast.comp (kR78Step25_isCast d M N P) (IsCast.comp (kR78Step26_isCast d M N P) (IsCast.comp (kR78Step27_isCast d M N P) (IsCast.comp (kR78Step28_isCast d M N P) (IsCast.comp (kR78Step29_isCast d M N P) (kR78Step30_isCast d M N P))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
