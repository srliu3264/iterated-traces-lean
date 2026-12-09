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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts7

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep37` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR108` (κ of the word before) and `kR109` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep37` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts7): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR108Word14 d M N P = RcLSideBLeaf.kR109Word13 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep37`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep37 d M N P).hom ≫ (RcLSideBLeaf.kR109C d M N P).hom = (RcLSideBLeaf.kR108C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep37 d M N P) := by
  simp only [kR108C, kR109C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep37 d M N P) (IsCast.comp (kR109Step1_isCast d M N P) (IsCast.comp (kR109Step2_isCast d M N P) (IsCast.comp (kR109Step3_isCast d M N P) (IsCast.comp (kR109Step4_isCast d M N P) (IsCast.comp (kR109Step5_isCast d M N P) (IsCast.comp (kR109Step6_isCast d M N P) (IsCast.comp (kR109Step7_isCast d M N P) (IsCast.comp (kR109Step8_isCast d M N P) (IsCast.comp (kR109Step9_isCast d M N P) (IsCast.comp (kR109Step10_isCast d M N P) (IsCast.comp (kR109Step11_isCast d M N P) (IsCast.comp (kR109Step12_isCast d M N P) (kR109Step13_isCast d M N P)))))))))))))) (IsCast.comp (IsCast.comp (kR108Step1_isCast d M N P) (IsCast.comp (kR108Step2_isCast d M N P) (IsCast.comp (kR108Step3_isCast d M N P) (IsCast.comp (kR108Step4_isCast d M N P) (IsCast.comp (kR108Step5_isCast d M N P) (IsCast.comp (kR108Step6_isCast d M N P) (IsCast.comp (kR108Step7_isCast d M N P) (IsCast.comp (kR108Step8_isCast d M N P) (IsCast.comp (kR108Step9_isCast d M N P) (IsCast.comp (kR108Step10_isCast d M N P) (IsCast.comp (kR108Step11_isCast d M N P) (IsCast.comp (kR108Step12_isCast d M N P) (IsCast.comp (kR108Step13_isCast d M N P) (kR108Step14_isCast d M N P)))))))))))))) (IsCast.eqToHom _))


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
