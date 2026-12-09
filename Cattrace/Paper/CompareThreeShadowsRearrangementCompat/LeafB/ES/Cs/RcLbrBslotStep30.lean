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
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep30` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR101` (κ of the word before) and `kR102` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep30` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep30 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR101Word21 d M N P = RcLSideBLeaf.kR102Word20 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep30`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep30 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep30 d M N P).hom ≫ (RcLSideBLeaf.kR102C d M N P).hom = (RcLSideBLeaf.kR101C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep30 d M N P) := by
  simp only [kR101C, kR102C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR101C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep30 d M N P) (CastConj.cast_left (kR101Step1_isCast d M N P) (CastConj.cast_left (kR101Step2_isCast d M N P) (CastConj.comp_left (kR102Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR101Step4_isCast d M N P) (CastConj.comp_left (kR102Step3_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR102Step7_isCast d M N P) (IsCast.comp (kR102Step8_isCast d M N P) (IsCast.comp (kR102Step9_isCast d M N P) (IsCast.comp (kR102Step10_isCast d M N P) (IsCast.comp (kR102Step11_isCast d M N P) (IsCast.comp (kR102Step12_isCast d M N P) (IsCast.comp (kR102Step13_isCast d M N P) (IsCast.comp (kR102Step14_isCast d M N P) (IsCast.comp (kR102Step15_isCast d M N P) (IsCast.comp (kR102Step16_isCast d M N P) (IsCast.comp (kR102Step17_isCast d M N P) (IsCast.comp (kR102Step18_isCast d M N P) (IsCast.comp (kR102Step19_isCast d M N P) (kR102Step20_isCast d M N P))))))))))))))) (IsCast.comp (kR101Step8_isCast d M N P) (IsCast.comp (kR101Step9_isCast d M N P) (IsCast.comp (kR101Step10_isCast d M N P) (IsCast.comp (kR101Step11_isCast d M N P) (IsCast.comp (kR101Step12_isCast d M N P) (IsCast.comp (kR101Step13_isCast d M N P) (IsCast.comp (kR101Step14_isCast d M N P) (IsCast.comp (kR101Step15_isCast d M N P) (IsCast.comp (kR101Step16_isCast d M N P) (IsCast.comp (kR101Step17_isCast d M N P) (IsCast.comp (kR101Step18_isCast d M N P) (IsCast.comp (kR101Step19_isCast d M N P) (IsCast.comp (kR101Step20_isCast d M N P) (kR101Step21_isCast d M N P)))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
