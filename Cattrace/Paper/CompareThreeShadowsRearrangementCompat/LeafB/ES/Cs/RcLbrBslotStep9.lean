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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep9` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR80` (κ of the word before) and `kR81` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep9` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR80Word28 d M N P = RcLSideBLeaf.kR81Word27 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep9`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep9 d M N P).hom ≫ (RcLSideBLeaf.kR81C d M N P).hom = (RcLSideBLeaf.kR80C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep9 d M N P) := by
  simp only [kR80C, kR81C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR80C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep9 d M N P) (CastConj.cast_left (kR80Step1_isCast d M N P) (CastConj.cast_left (kR80Step2_isCast d M N P) (CastConj.cast_left (kR80Step3_isCast d M N P) (CastConj.cast_left (kR80Step4_isCast d M N P) (CastConj.cast_left (kR80Step5_isCast d M N P) (CastConj.cast_left (kR80Step6_isCast d M N P) (CastConj.cast_left (kR80Step7_isCast d M N P) (CastConj.comp_left (kR81Step1_isCast d M N P) (CastConj.comp_left (kR81Step2_isCast d M N P) (CastConj.comp_left (kR81Step3_isCast d M N P) (CastConj.comp_left (kR81Step4_isCast d M N P) (CastConj.comp_left (kR81Step5_isCast d M N P) (CastConj.comp_left (kR81Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR80Step12_isCast d M N P) (CastConj.comp_left (kR81Step11_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR80Step14_isCast d M N P) (CastConj.comp_left (kR81Step13_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR81Step17_isCast d M N P) (IsCast.comp (kR81Step18_isCast d M N P) (IsCast.comp (kR81Step19_isCast d M N P) (IsCast.comp (kR81Step20_isCast d M N P) (IsCast.comp (kR81Step21_isCast d M N P) (IsCast.comp (kR81Step22_isCast d M N P) (IsCast.comp (kR81Step23_isCast d M N P) (IsCast.comp (kR81Step24_isCast d M N P) (IsCast.comp (kR81Step25_isCast d M N P) (IsCast.comp (kR81Step26_isCast d M N P) (kR81Step27_isCast d M N P)))))))))))) (IsCast.comp (kR80Step18_isCast d M N P) (IsCast.comp (kR80Step19_isCast d M N P) (IsCast.comp (kR80Step20_isCast d M N P) (IsCast.comp (kR80Step21_isCast d M N P) (IsCast.comp (kR80Step22_isCast d M N P) (IsCast.comp (kR80Step23_isCast d M N P) (IsCast.comp (kR80Step24_isCast d M N P) (IsCast.comp (kR80Step25_isCast d M N P) (IsCast.comp (kR80Step26_isCast d M N P) (IsCast.comp (kR80Step27_isCast d M N P) (kR80Step28_isCast d M N P))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
