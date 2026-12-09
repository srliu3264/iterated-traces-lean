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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep27` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL61` (κ of the word before) and `kL62` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep27` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL61Word12 d M N P = RcLSideALeaf.kL62Word11 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep27`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep27 d M N P).hom ≫ (RcLSideALeaf.kL62C d M N P).hom = (RcLSideALeaf.kL61C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep27 d M N P) := by
  simp only [kL61C, kL62C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL61C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep27 d M N P) (CastConj.cast_left (kL61Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kL62Step4_isCast d M N P) (IsCast.comp (kL62Step5_isCast d M N P) (IsCast.comp (kL62Step6_isCast d M N P) (IsCast.comp (kL62Step7_isCast d M N P) (IsCast.comp (kL62Step8_isCast d M N P) (IsCast.comp (kL62Step9_isCast d M N P) (IsCast.comp (kL62Step10_isCast d M N P) (kL62Step11_isCast d M N P))))))))) (IsCast.comp (kL61Step5_isCast d M N P) (IsCast.comp (kL61Step6_isCast d M N P) (IsCast.comp (kL61Step7_isCast d M N P) (IsCast.comp (kL61Step8_isCast d M N P) (IsCast.comp (kL61Step9_isCast d M N P) (IsCast.comp (kL61Step10_isCast d M N P) (IsCast.comp (kL61Step11_isCast d M N P) (kL61Step12_isCast d M N P))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
