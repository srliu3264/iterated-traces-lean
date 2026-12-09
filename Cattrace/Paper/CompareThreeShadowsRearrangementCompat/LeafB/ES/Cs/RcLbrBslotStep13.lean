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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep13` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR84` (κ of the word before) and `kR85` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep13` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR84Word24 d M N P = RcLSideBLeaf.kR85Word23 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep13`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep13 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep13 d M N P).hom ≫ (RcLSideBLeaf.kR85C d M N P).hom = (RcLSideBLeaf.kR84C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep13 d M N P) := by
  simp only [kR84C, kR85C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR84C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep13 d M N P) (CastConj.cast_left (kR84Step1_isCast d M N P) (CastConj.cast_left (kR84Step2_isCast d M N P) (CastConj.cast_left (kR84Step3_isCast d M N P) (CastConj.comp_left (kR85Step1_isCast d M N P) (CastConj.comp_left (kR85Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR84Step8_isCast d M N P) (CastConj.comp_left (kR85Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR84Step10_isCast d M N P) (CastConj.comp_left (kR85Step9_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR85Step13_isCast d M N P) (IsCast.comp (kR85Step14_isCast d M N P) (IsCast.comp (kR85Step15_isCast d M N P) (IsCast.comp (kR85Step16_isCast d M N P) (IsCast.comp (kR85Step17_isCast d M N P) (IsCast.comp (kR85Step18_isCast d M N P) (IsCast.comp (kR85Step19_isCast d M N P) (IsCast.comp (kR85Step20_isCast d M N P) (IsCast.comp (kR85Step21_isCast d M N P) (IsCast.comp (kR85Step22_isCast d M N P) (kR85Step23_isCast d M N P)))))))))))) (IsCast.comp (kR84Step14_isCast d M N P) (IsCast.comp (kR84Step15_isCast d M N P) (IsCast.comp (kR84Step16_isCast d M N P) (IsCast.comp (kR84Step17_isCast d M N P) (IsCast.comp (kR84Step18_isCast d M N P) (IsCast.comp (kR84Step19_isCast d M N P) (IsCast.comp (kR84Step20_isCast d M N P) (IsCast.comp (kR84Step21_isCast d M N P) (IsCast.comp (kR84Step22_isCast d M N P) (IsCast.comp (kR84Step23_isCast d M N P) (kR84Step24_isCast d M N P))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
