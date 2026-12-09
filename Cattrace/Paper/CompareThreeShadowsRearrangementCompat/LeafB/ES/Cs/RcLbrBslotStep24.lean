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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep24` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR95` (κ of the word before) and `kR96` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep24` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep24 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR95Word27 d M N P = RcLSideBLeaf.kR96Word26 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep24`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep24 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep24 d M N P).hom ≫ (RcLSideBLeaf.kR96C d M N P).hom = (RcLSideBLeaf.kR95C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep24 d M N P) := by
  simp only [kR95C, kR96C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR95C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep24 d M N P) (CastConj.cast_left (kR95Step1_isCast d M N P) (CastConj.cast_left (kR95Step2_isCast d M N P) (CastConj.cast_left (kR95Step3_isCast d M N P) (CastConj.cast_left (kR95Step4_isCast d M N P) (CastConj.cast_left (kR95Step5_isCast d M N P) (CastConj.cast_left (kR95Step6_isCast d M N P) (CastConj.cast_left (kR95Step7_isCast d M N P) (CastConj.cast_left (kR95Step8_isCast d M N P) (CastConj.comp_left (kR96Step1_isCast d M N P) (CastConj.comp_left (kR96Step2_isCast d M N P) (CastConj.comp_left (kR96Step3_isCast d M N P) (CastConj.comp_left (kR96Step4_isCast d M N P) (CastConj.comp_left (kR96Step5_isCast d M N P) (CastConj.comp_left (kR96Step6_isCast d M N P) (CastConj.comp_left (kR96Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR95Step10_isCast d M N P) (CastConj.comp_left (kR96Step9_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR96Step13_isCast d M N P) (IsCast.comp (kR96Step14_isCast d M N P) (IsCast.comp (kR96Step15_isCast d M N P) (IsCast.comp (kR96Step16_isCast d M N P) (IsCast.comp (kR96Step17_isCast d M N P) (IsCast.comp (kR96Step18_isCast d M N P) (IsCast.comp (kR96Step19_isCast d M N P) (IsCast.comp (kR96Step20_isCast d M N P) (IsCast.comp (kR96Step21_isCast d M N P) (IsCast.comp (kR96Step22_isCast d M N P) (IsCast.comp (kR96Step23_isCast d M N P) (IsCast.comp (kR96Step24_isCast d M N P) (IsCast.comp (kR96Step25_isCast d M N P) (kR96Step26_isCast d M N P))))))))))))))) (IsCast.comp (kR95Step14_isCast d M N P) (IsCast.comp (kR95Step15_isCast d M N P) (IsCast.comp (kR95Step16_isCast d M N P) (IsCast.comp (kR95Step17_isCast d M N P) (IsCast.comp (kR95Step18_isCast d M N P) (IsCast.comp (kR95Step19_isCast d M N P) (IsCast.comp (kR95Step20_isCast d M N P) (IsCast.comp (kR95Step21_isCast d M N P) (IsCast.comp (kR95Step22_isCast d M N P) (IsCast.comp (kR95Step23_isCast d M N P) (IsCast.comp (kR95Step24_isCast d M N P) (IsCast.comp (kR95Step25_isCast d M N P) (IsCast.comp (kR95Step26_isCast d M N P) (kR95Step27_isCast d M N P)))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
