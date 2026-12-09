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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep27` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR98` (κ of the word before) and `kR99` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep27` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR98Word24 d M N P = RcLSideBLeaf.kR99Word23 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep27`** (engine kind `box_across_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep27 d M N P).hom ≫ (RcLSideBLeaf.kR99C d M N P).hom = (RcLSideBLeaf.kR98C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep27 d M N P) := by
  simp only [kR98C, kR99C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR98C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep27 d M N P) (CastConj.cast_left (kR98Step1_isCast d M N P) (CastConj.cast_left (kR98Step2_isCast d M N P) (CastConj.cast_left (kR98Step3_isCast d M N P) (CastConj.cast_left (kR98Step4_isCast d M N P) (CastConj.cast_left (kR98Step5_isCast d M N P) (CastConj.comp_left (kR99Step1_isCast d M N P) (CastConj.comp_left (kR99Step2_isCast d M N P) (CastConj.comp_left (kR99Step3_isCast d M N P) (CastConj.comp_left (kR99Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR98Step7_isCast d M N P) (CastConj.comp_left (kR99Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR99Step10_isCast d M N P) (IsCast.comp (kR99Step11_isCast d M N P) (IsCast.comp (kR99Step12_isCast d M N P) (IsCast.comp (kR99Step13_isCast d M N P) (IsCast.comp (kR99Step14_isCast d M N P) (IsCast.comp (kR99Step15_isCast d M N P) (IsCast.comp (kR99Step16_isCast d M N P) (IsCast.comp (kR99Step17_isCast d M N P) (IsCast.comp (kR99Step18_isCast d M N P) (IsCast.comp (kR99Step19_isCast d M N P) (IsCast.comp (kR99Step20_isCast d M N P) (IsCast.comp (kR99Step21_isCast d M N P) (IsCast.comp (kR99Step22_isCast d M N P) (kR99Step23_isCast d M N P))))))))))))))) (IsCast.comp (kR98Step11_isCast d M N P) (IsCast.comp (kR98Step12_isCast d M N P) (IsCast.comp (kR98Step13_isCast d M N P) (IsCast.comp (kR98Step14_isCast d M N P) (IsCast.comp (kR98Step15_isCast d M N P) (IsCast.comp (kR98Step16_isCast d M N P) (IsCast.comp (kR98Step17_isCast d M N P) (IsCast.comp (kR98Step18_isCast d M N P) (IsCast.comp (kR98Step19_isCast d M N P) (IsCast.comp (kR98Step20_isCast d M N P) (IsCast.comp (kR98Step21_isCast d M N P) (IsCast.comp (kR98Step22_isCast d M N P) (IsCast.comp (kR98Step23_isCast d M N P) (kR98Step24_isCast d M N P)))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
