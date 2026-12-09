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
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep32` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL66` (κ of the word before) and `kL67` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep32` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep32 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL66Word7 d M N P = RcLSideALeaf.kL67Word6 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep32`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep32 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep32 d M N P).hom ≫ (RcLSideALeaf.kL67C d M N P).hom = (RcLSideALeaf.kL66C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep32 d M N P) := by
  simp only [kL66C, kL67C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep32 d M N P) (IsCast.comp (kL67Step1_isCast d M N P) (IsCast.comp (kL67Step2_isCast d M N P) (IsCast.comp (kL67Step3_isCast d M N P) (IsCast.comp (kL67Step4_isCast d M N P) (IsCast.comp (kL67Step5_isCast d M N P) (kL67Step6_isCast d M N P))))))) (IsCast.comp (IsCast.comp (kL66Step1_isCast d M N P) (IsCast.comp (kL66Step2_isCast d M N P) (IsCast.comp (kL66Step3_isCast d M N P) (IsCast.comp (kL66Step4_isCast d M N P) (IsCast.comp (kL66Step5_isCast d M N P) (IsCast.comp (kL66Step6_isCast d M N P) (kL66Step7_isCast d M N P))))))) (IsCast.eqToHom _))


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
