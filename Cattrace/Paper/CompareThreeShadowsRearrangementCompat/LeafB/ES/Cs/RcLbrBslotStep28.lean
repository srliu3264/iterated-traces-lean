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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep28` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR99` (κ of the word before) and `kR100` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep28` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep28 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR99Word23 d M N P = RcLSideBLeaf.kR100Word22 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep28`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep28 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep28 d M N P).hom ≫ (RcLSideBLeaf.kR100C d M N P).hom = (RcLSideBLeaf.kR99C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep28 d M N P) := by
  simp only [kR99C, kR100C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR99C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep28 d M N P) (CastConj.cast_left (kR99Step1_isCast d M N P) (CastConj.cast_left (kR99Step2_isCast d M N P) (CastConj.cast_left (kR99Step3_isCast d M N P) (CastConj.cast_left (kR99Step4_isCast d M N P) (CastConj.comp_left (kR100Step1_isCast d M N P) (CastConj.comp_left (kR100Step2_isCast d M N P) (CastConj.comp_left (kR100Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR99Step6_isCast d M N P) (CastConj.comp_left (kR100Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR100Step9_isCast d M N P) (IsCast.comp (kR100Step10_isCast d M N P) (IsCast.comp (kR100Step11_isCast d M N P) (IsCast.comp (kR100Step12_isCast d M N P) (IsCast.comp (kR100Step13_isCast d M N P) (IsCast.comp (kR100Step14_isCast d M N P) (IsCast.comp (kR100Step15_isCast d M N P) (IsCast.comp (kR100Step16_isCast d M N P) (IsCast.comp (kR100Step17_isCast d M N P) (IsCast.comp (kR100Step18_isCast d M N P) (IsCast.comp (kR100Step19_isCast d M N P) (IsCast.comp (kR100Step20_isCast d M N P) (IsCast.comp (kR100Step21_isCast d M N P) (kR100Step22_isCast d M N P))))))))))))))) (IsCast.comp (kR99Step10_isCast d M N P) (IsCast.comp (kR99Step11_isCast d M N P) (IsCast.comp (kR99Step12_isCast d M N P) (IsCast.comp (kR99Step13_isCast d M N P) (IsCast.comp (kR99Step14_isCast d M N P) (IsCast.comp (kR99Step15_isCast d M N P) (IsCast.comp (kR99Step16_isCast d M N P) (IsCast.comp (kR99Step17_isCast d M N P) (IsCast.comp (kR99Step18_isCast d M N P) (IsCast.comp (kR99Step19_isCast d M N P) (IsCast.comp (kR99Step20_isCast d M N P) (IsCast.comp (kR99Step21_isCast d M N P) (IsCast.comp (kR99Step22_isCast d M N P) (kR99Step23_isCast d M N P)))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
