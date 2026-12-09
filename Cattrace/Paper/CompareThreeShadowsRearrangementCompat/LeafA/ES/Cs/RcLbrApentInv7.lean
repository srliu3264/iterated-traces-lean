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
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrApentInv7` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL119` (κ of the word before) and `kL120` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrApentStep7` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts10): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrApentInv7 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL119Word11 d M N P = RcLSideALeaf.kL120Word12 d M N P := rfl

/-- **κ-square of the cast step `rcLbrApentInv7`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrApentInv7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcLbrApentStep7 d M N P).symm).hom ≫ (RcLSideALeaf.kL120C d M N P).hom = (RcLSideALeaf.kL119C d M N P).hom ≫ eqToHom (castEnd_rcLbrApentInv7 d M N P) := by
  simp only [kL119C, kL120C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL119C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left ((IsCastIso.symm (Cattrace.TwoDualizableData.isCast_rcLbrApentStep7 d M N P))) (CastConj.cast_left (kL119Step1_isCast d M N P) (CastConj.cast_left (kL119Step2_isCast d M N P) (CastConj.cast_left (kL119Step3_isCast d M N P) (CastConj.cast_left (kL119Step4_isCast d M N P) (CastConj.cast_left (kL119Step5_isCast d M N P) (CastConj.cast_left (kL119Step6_isCast d M N P) (CastConj.cast_left (kL119Step7_isCast d M N P) (CastConj.cast_left (kL119Step8_isCast d M N P) (CastConj.comp_left (kL120Step1_isCast d M N P) (CastConj.comp_left (kL120Step2_isCast d M N P) (CastConj.comp_left (kL120Step3_isCast d M N P) (CastConj.comp_left (kL120Step4_isCast d M N P) (CastConj.comp_left (kL120Step5_isCast d M N P) (CastConj.comp_left (kL120Step6_isCast d M N P) (CastConj.comp_left (kL120Step7_isCast d M N P) (CastConj.comp_left (kL120Step8_isCast d M N P) (CastConj.comp_left (kL120Step9_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
