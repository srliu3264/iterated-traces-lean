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
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrApentInv10` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL116` (κ of the word before) and `kL117` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrApentStep10` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts10): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrApentInv10 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL116Word8 d M N P = RcLSideALeaf.kL117Word9 d M N P := rfl

/-- **κ-square of the cast step `rcLbrApentInv10`** (engine kind `whole`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrApentInv10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    ((rcLbrApentStep10 d M N P).symm).hom ≫ (RcLSideALeaf.kL117C d M N P).hom = (RcLSideALeaf.kL116C d M N P).hom ≫ eqToHom (castEnd_rcLbrApentInv10 d M N P) := by
  simp only [kL116C, kL117C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL116C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left ((IsCastIso.symm (Cattrace.TwoDualizableData.isCast_rcLbrApentStep10 d M N P))) (CastConj.cast_left (kL116Step1_isCast d M N P) (CastConj.cast_left (kL116Step2_isCast d M N P) (CastConj.cast_left (kL116Step3_isCast d M N P) (CastConj.cast_left (kL116Step4_isCast d M N P) (CastConj.cast_left (kL116Step5_isCast d M N P) (CastConj.comp_left (kL117Step1_isCast d M N P) (CastConj.comp_left (kL117Step2_isCast d M N P) (CastConj.comp_left (kL117Step3_isCast d M N P) (CastConj.comp_left (kL117Step4_isCast d M N P) (CastConj.comp_left (kL117Step5_isCast d M N P) (CastConj.comp_left (kL117Step6_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
