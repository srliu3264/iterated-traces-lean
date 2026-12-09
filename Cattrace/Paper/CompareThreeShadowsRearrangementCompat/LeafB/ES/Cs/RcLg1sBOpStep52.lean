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

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep52` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR51` (κ of the word before) and `kR52` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sBOpStep52_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep52 d M N P) := by
  unfold rcLg1sBOpStep52
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLg1sBOpStep52 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR51Word3 d M N P = RcLSideBLeaf.kR52Word2 d M N P := rfl

/-- **κ-square of the cast step `rcLg1sBOpStep52`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep52 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep52 d M N P).hom ≫ (RcLSideBLeaf.kR52C d M N P).hom = (RcLSideBLeaf.kR51C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep52 d M N P) := by
  simp only [kR51C, kR52C, Iso.trans_hom]
  exact IsCast.ext (IsCast.comp (rcLg1sBOpStep52_isCast d M N P) (IsCast.comp (kR52Step1_isCast d M N P) (kR52Step2_isCast d M N P))) (IsCast.comp (IsCast.comp (kR51Step1_isCast d M N P) (IsCast.comp (kR51Step2_isCast d M N P) (kR51Step3_isCast d M N P))) (IsCast.eqToHom _))


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
