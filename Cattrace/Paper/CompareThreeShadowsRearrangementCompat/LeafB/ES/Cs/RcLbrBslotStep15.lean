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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep15` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR86` (κ of the word before) and `kR87` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep15` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts5): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR86Word22 d M N P = RcLSideBLeaf.kR87Word21 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep15`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep15 d M N P).hom ≫ (RcLSideBLeaf.kR87C d M N P).hom = (RcLSideBLeaf.kR86C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep15 d M N P) := by
  simp only [kR86C, kR87C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR86C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep15 d M N P) (CastConj.cast_left (kR86Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR86Step6_isCast d M N P) (CastConj.comp_left (kR87Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR86Step8_isCast d M N P) (CastConj.comp_left (kR87Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR87Step11_isCast d M N P) (IsCast.comp (kR87Step12_isCast d M N P) (IsCast.comp (kR87Step13_isCast d M N P) (IsCast.comp (kR87Step14_isCast d M N P) (IsCast.comp (kR87Step15_isCast d M N P) (IsCast.comp (kR87Step16_isCast d M N P) (IsCast.comp (kR87Step17_isCast d M N P) (IsCast.comp (kR87Step18_isCast d M N P) (IsCast.comp (kR87Step19_isCast d M N P) (IsCast.comp (kR87Step20_isCast d M N P) (kR87Step21_isCast d M N P)))))))))))) (IsCast.comp (kR86Step12_isCast d M N P) (IsCast.comp (kR86Step13_isCast d M N P) (IsCast.comp (kR86Step14_isCast d M N P) (IsCast.comp (kR86Step15_isCast d M N P) (IsCast.comp (kR86Step16_isCast d M N P) (IsCast.comp (kR86Step17_isCast d M N P) (IsCast.comp (kR86Step18_isCast d M N P) (IsCast.comp (kR86Step19_isCast d M N P) (IsCast.comp (kR86Step20_isCast d M N P) (IsCast.comp (kR86Step21_isCast d M N P) (kR86Step22_isCast d M N P))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
