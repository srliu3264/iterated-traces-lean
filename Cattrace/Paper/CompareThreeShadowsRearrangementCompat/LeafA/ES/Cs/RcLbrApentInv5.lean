import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts10

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrApentInv5` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL121` (κ of the word before) and `kL122` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrApentStep5` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts10): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrApentInv5 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL121Word13 d M N P = RcLSideALeaf.kL122Word14 d M N P := rfl

/-- **κ-square of the cast step `rcLbrApentInv5`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrApentInv5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcLbrApentStep5 d M N P).symm).hom ≫ (RcLSideALeaf.kL122C d M N P).hom = (RcLSideALeaf.kL121C d M N P).hom ≫ eqToHom (castEnd_rcLbrApentInv5 d M N P) := by
  simp only [kL121C, kL122C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL121C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left ((IsCastIso.symm (Cattrace.TwoDualizableData.isCast_rcLbrApentStep5 d M N P))) (CastConj.cast_left (kL121Step1_isCast d M N P) (CastConj.cast_left (kL121Step2_isCast d M N P) (CastConj.cast_left (kL121Step3_isCast d M N P) (CastConj.cast_left (kL121Step4_isCast d M N P) (CastConj.cast_left (kL121Step5_isCast d M N P) (CastConj.cast_left (kL121Step6_isCast d M N P) (CastConj.cast_left (kL121Step7_isCast d M N P) (CastConj.cast_left (kL121Step8_isCast d M N P) (CastConj.cast_left (kL121Step9_isCast d M N P) (CastConj.cast_left (kL121Step10_isCast d M N P) (CastConj.comp_left (kL122Step1_isCast d M N P) (CastConj.comp_left (kL122Step2_isCast d M N P) (CastConj.comp_left (kL122Step3_isCast d M N P) (CastConj.comp_left (kL122Step4_isCast d M N P) (CastConj.comp_left (kL122Step5_isCast d M N P) (CastConj.comp_left (kL122Step6_isCast d M N P) (CastConj.comp_left (kL122Step7_isCast d M N P) (CastConj.comp_left (kL122Step8_isCast d M N P) (CastConj.comp_left (kL122Step9_isCast d M N P) (CastConj.comp_left (kL122Step10_isCast d M N P) (CastConj.comp_left (kL122Step11_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
