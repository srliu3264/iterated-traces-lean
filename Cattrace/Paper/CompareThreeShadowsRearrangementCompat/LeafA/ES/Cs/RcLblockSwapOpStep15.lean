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

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLblockSwapOpStep15` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR14` (κ of the word before) and `kR15` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLblockSwapOpStep15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLblockSwapOpStep15 d M N P) := by
  unfold rcLblockSwapOpStep15
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLblockSwapOpStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR14Word22 d M N P = RcLSideALeaf.kR15Word23 d M N P := rfl

/-- **κ-square of the cast step `rcLblockSwapOpStep15`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLblockSwapOpStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep15 d M N P).hom ≫ (RcLSideALeaf.kR15C d M N P).hom = (RcLSideALeaf.kR14C d M N P).hom ≫ eqToHom (castEnd_rcLblockSwapOpStep15 d M N P) := by
  simp only [kR14C, kR15C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR14C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLblockSwapOpStep15_isCast d M N P) (CastConj.comp_left (kR15Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR14Step15_isCast d M N P) (CastConj.comp_left (kR15Step16_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR14Step17_isCast d M N P) (CastConj.comp_left (kR15Step18_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR14Step20_isCast d M N P) (CastConj.cast_left (kR14Step21_isCast d M N P) (CastConj.comp_left (kR15Step21_isCast d M N P) (CastConj.comp_left (kR15Step22_isCast d M N P) (CastConj.refl _)))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
