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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep25` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR96` (κ of the word before) and `kR97` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep25` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep25 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR96Word26 d M N P = RcLSideBLeaf.kR97Word25 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep25`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep25 d M N P).hom ≫ (RcLSideBLeaf.kR97C d M N P).hom = (RcLSideBLeaf.kR96C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep25 d M N P) := by
  simp only [kR96C, kR97C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR96C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep25 d M N P) (CastConj.cast_left (kR96Step1_isCast d M N P) (CastConj.cast_left (kR96Step2_isCast d M N P) (CastConj.cast_left (kR96Step3_isCast d M N P) (CastConj.cast_left (kR96Step4_isCast d M N P) (CastConj.cast_left (kR96Step5_isCast d M N P) (CastConj.cast_left (kR96Step6_isCast d M N P) (CastConj.cast_left (kR96Step7_isCast d M N P) (CastConj.comp_left (kR97Step1_isCast d M N P) (CastConj.comp_left (kR97Step2_isCast d M N P) (CastConj.comp_left (kR97Step3_isCast d M N P) (CastConj.comp_left (kR97Step4_isCast d M N P) (CastConj.comp_left (kR97Step5_isCast d M N P) (CastConj.comp_left (kR97Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR96Step9_isCast d M N P) (CastConj.comp_left (kR97Step8_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR97Step12_isCast d M N P) (IsCast.comp (kR97Step13_isCast d M N P) (IsCast.comp (kR97Step14_isCast d M N P) (IsCast.comp (kR97Step15_isCast d M N P) (IsCast.comp (kR97Step16_isCast d M N P) (IsCast.comp (kR97Step17_isCast d M N P) (IsCast.comp (kR97Step18_isCast d M N P) (IsCast.comp (kR97Step19_isCast d M N P) (IsCast.comp (kR97Step20_isCast d M N P) (IsCast.comp (kR97Step21_isCast d M N P) (IsCast.comp (kR97Step22_isCast d M N P) (IsCast.comp (kR97Step23_isCast d M N P) (IsCast.comp (kR97Step24_isCast d M N P) (kR97Step25_isCast d M N P))))))))))))))) (IsCast.comp (kR96Step13_isCast d M N P) (IsCast.comp (kR96Step14_isCast d M N P) (IsCast.comp (kR96Step15_isCast d M N P) (IsCast.comp (kR96Step16_isCast d M N P) (IsCast.comp (kR96Step17_isCast d M N P) (IsCast.comp (kR96Step18_isCast d M N P) (IsCast.comp (kR96Step19_isCast d M N P) (IsCast.comp (kR96Step20_isCast d M N P) (IsCast.comp (kR96Step21_isCast d M N P) (IsCast.comp (kR96Step22_isCast d M N P) (IsCast.comp (kR96Step23_isCast d M N P) (IsCast.comp (kR96Step24_isCast d M N P) (IsCast.comp (kR96Step25_isCast d M N P) (kR96Step26_isCast d M N P)))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
