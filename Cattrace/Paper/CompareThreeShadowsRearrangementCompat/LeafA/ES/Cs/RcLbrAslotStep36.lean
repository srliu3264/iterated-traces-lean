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
# rcL_sideA_leaf: the κ-square of the cast step `rcLbrAslotStep36` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL70` (κ of the word before) and `kL71` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrAslotStep36` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts2): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrAslotStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL70Word3 d M N P = RcLSideALeaf.kL71Word2 d M N P := rfl

/-- **κ-square of the cast step `rcLbrAslotStep36`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrAslotStep36 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrAslotStep36 d M N P).hom ≫ (RcLSideALeaf.kL71C d M N P).hom = (RcLSideALeaf.kL70C d M N P).hom ≫ eqToHom (castEnd_rcLbrAslotStep36 d M N P) := by
  simp only [kL70C, kL71C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.isCast_rcLbrAslotStep36 d M N P) (IsCast.comp (kL71Step1_isCast d M N P) (kL71Step2_isCast d M N P))) (IsCast.comp (IsCast.comp (kL70Step1_isCast d M N P) (IsCast.comp (kL70Step2_isCast d M N P) (kL70Step3_isCast d M N P))) (IsCast.eqToHom _))


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
