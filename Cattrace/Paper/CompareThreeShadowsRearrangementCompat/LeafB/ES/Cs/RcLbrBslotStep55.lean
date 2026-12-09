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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep55` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR126` (κ of the word before) and `kR127` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep55` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts8): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR126Word8 d M N P = RcLSideBLeaf.kR127Word7 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep55`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep55 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep55 d M N P).hom ≫ (RcLSideBLeaf.kR127C d M N P).hom = (RcLSideBLeaf.kR126C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep55 d M N P) := by
  simp only [kR126C, kR127C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR126C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep55 d M N P) (CastConj.cast_left (kR126Step1_isCast d M N P) (CastConj.cast_left (kR126Step2_isCast d M N P) (CastConj.cast_left (kR126Step3_isCast d M N P) (CastConj.comp_left (kR127Step1_isCast d M N P) (CastConj.comp_left (kR127Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR126Step5_isCast d M N P) (CastConj.cast_left (kR126Step6_isCast d M N P) (CastConj.cast_left (kR126Step7_isCast d M N P) (CastConj.comp_left (kR127Step4_isCast d M N P) (CastConj.comp_left (kR127Step5_isCast d M N P) (CastConj.comp_left (kR127Step6_isCast d M N P) (CastConj.refl _)))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
