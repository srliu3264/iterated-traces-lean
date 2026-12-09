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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep44` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR115` (κ of the word before) and `kR116` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep44` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts7): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep44 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR115Word7 d M N P = RcLSideBLeaf.kR116Word6 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep44`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep44 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep44 d M N P).hom ≫ (RcLSideBLeaf.kR116C d M N P).hom = (RcLSideBLeaf.kR115C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep44 d M N P) := by
  simp only [kR115C, kR116C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep44 d M N P) (IsCast.comp (kR116Step1_isCast d M N P) (IsCast.comp (kR116Step2_isCast d M N P) (IsCast.comp (kR116Step3_isCast d M N P) (IsCast.comp (kR116Step4_isCast d M N P) (IsCast.comp (kR116Step5_isCast d M N P) (kR116Step6_isCast d M N P))))))) (IsCast.comp (IsCast.comp (kR115Step1_isCast d M N P) (IsCast.comp (kR115Step2_isCast d M N P) (IsCast.comp (kR115Step3_isCast d M N P) (IsCast.comp (kR115Step4_isCast d M N P) (IsCast.comp (kR115Step5_isCast d M N P) (IsCast.comp (kR115Step6_isCast d M N P) (kR115Step7_isCast d M N P))))))) (IsCast.eqToHom _))


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
