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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep2` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR73` (κ of the word before) and `kR74` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep2` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR73Word35 d M N P = RcLSideBLeaf.kR74Word34 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep2`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep2 d M N P).hom ≫ (RcLSideBLeaf.kR74C d M N P).hom = (RcLSideBLeaf.kR73C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep2 d M N P) := by
  simp only [kR73C, kR74C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR73C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep2 d M N P) (CastConj.cast_left (kR73Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR73Step5_isCast d M N P) (CastConj.cast_left (kR73Step6_isCast d M N P) (CastConj.cast_left (kR73Step7_isCast d M N P) (CastConj.cast_left (kR73Step8_isCast d M N P) (CastConj.cast_left (kR73Step9_isCast d M N P) (CastConj.cast_left (kR73Step10_isCast d M N P) (CastConj.cast_left (kR73Step11_isCast d M N P) (CastConj.cast_left (kR73Step12_isCast d M N P) (CastConj.cast_left (kR73Step13_isCast d M N P) (CastConj.cast_left (kR73Step14_isCast d M N P) (CastConj.comp_left (kR74Step4_isCast d M N P) (CastConj.comp_left (kR74Step5_isCast d M N P) (CastConj.comp_left (kR74Step6_isCast d M N P) (CastConj.comp_left (kR74Step7_isCast d M N P) (CastConj.comp_left (kR74Step8_isCast d M N P) (CastConj.comp_left (kR74Step9_isCast d M N P) (CastConj.comp_left (kR74Step10_isCast d M N P) (CastConj.comp_left (kR74Step11_isCast d M N P) (CastConj.comp_left (kR74Step12_isCast d M N P) (CastConj.comp_left (kR74Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR73Step19_isCast d M N P) (CastConj.comp_left (kR74Step18_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR73Step21_isCast d M N P) (CastConj.comp_left (kR74Step20_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR74Step24_isCast d M N P) (IsCast.comp (kR74Step25_isCast d M N P) (IsCast.comp (kR74Step26_isCast d M N P) (IsCast.comp (kR74Step27_isCast d M N P) (IsCast.comp (kR74Step28_isCast d M N P) (IsCast.comp (kR74Step29_isCast d M N P) (IsCast.comp (kR74Step30_isCast d M N P) (IsCast.comp (kR74Step31_isCast d M N P) (IsCast.comp (kR74Step32_isCast d M N P) (IsCast.comp (kR74Step33_isCast d M N P) (kR74Step34_isCast d M N P)))))))))))) (IsCast.comp (kR73Step25_isCast d M N P) (IsCast.comp (kR73Step26_isCast d M N P) (IsCast.comp (kR73Step27_isCast d M N P) (IsCast.comp (kR73Step28_isCast d M N P) (IsCast.comp (kR73Step29_isCast d M N P) (IsCast.comp (kR73Step30_isCast d M N P) (IsCast.comp (kR73Step31_isCast d M N P) (IsCast.comp (kR73Step32_isCast d M N P) (IsCast.comp (kR73Step33_isCast d M N P) (IsCast.comp (kR73Step34_isCast d M N P) (kR73Step35_isCast d M N P)))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
