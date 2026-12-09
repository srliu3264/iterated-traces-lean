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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep33` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR104` (κ of the word before) and `kR105` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep33` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep33 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR104Word18 d M N P = RcLSideBLeaf.kR105Word17 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep33`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep33 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep33 d M N P).hom ≫ (RcLSideBLeaf.kR105C d M N P).hom = (RcLSideBLeaf.kR104C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep33 d M N P) := by
  simp only [kR104C, kR105C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR104C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep33 d M N P) (CastConj.cast_left (kR104Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR105Step4_isCast d M N P) (IsCast.comp (kR105Step5_isCast d M N P) (IsCast.comp (kR105Step6_isCast d M N P) (IsCast.comp (kR105Step7_isCast d M N P) (IsCast.comp (kR105Step8_isCast d M N P) (IsCast.comp (kR105Step9_isCast d M N P) (IsCast.comp (kR105Step10_isCast d M N P) (IsCast.comp (kR105Step11_isCast d M N P) (IsCast.comp (kR105Step12_isCast d M N P) (IsCast.comp (kR105Step13_isCast d M N P) (IsCast.comp (kR105Step14_isCast d M N P) (IsCast.comp (kR105Step15_isCast d M N P) (IsCast.comp (kR105Step16_isCast d M N P) (kR105Step17_isCast d M N P))))))))))))))) (IsCast.comp (kR104Step5_isCast d M N P) (IsCast.comp (kR104Step6_isCast d M N P) (IsCast.comp (kR104Step7_isCast d M N P) (IsCast.comp (kR104Step8_isCast d M N P) (IsCast.comp (kR104Step9_isCast d M N P) (IsCast.comp (kR104Step10_isCast d M N P) (IsCast.comp (kR104Step11_isCast d M N P) (IsCast.comp (kR104Step12_isCast d M N P) (IsCast.comp (kR104Step13_isCast d M N P) (IsCast.comp (kR104Step14_isCast d M N P) (IsCast.comp (kR104Step15_isCast d M N P) (IsCast.comp (kR104Step16_isCast d M N P) (IsCast.comp (kR104Step17_isCast d M N P) (kR104Step18_isCast d M N P))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
