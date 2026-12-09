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
# rcL_sideB_leaf: the κ-square of the cast step `rcLbrBslotStep31` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR102` (κ of the word before) and `kR103` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.isCast_rcLbrBslotStep31` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafCasts6): cited, not restated. -/

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLbrBslotStep31 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR102Word20 d M N P = RcLSideBLeaf.kR103Word19 d M N P := rfl

/-- **κ-square of the cast step `rcLbrBslotStep31`** (engine kind `box_across_cross`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLbrBslotStep31 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLbrBslotStep31 d M N P).hom ≫ (RcLSideBLeaf.kR103C d M N P).hom = (RcLSideBLeaf.kR102C d M N P).hom ≫ eqToHom (castEnd_rcLbrBslotStep31 d M N P) := by
  simp only [kR102C, kR103C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR102C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.isCast_rcLbrBslotStep31 d M N P) (CastConj.cast_left (kR102Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR102Step3_isCast d M N P) (CastConj.comp_left (kR103Step2_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR103Step6_isCast d M N P) (IsCast.comp (kR103Step7_isCast d M N P) (IsCast.comp (kR103Step8_isCast d M N P) (IsCast.comp (kR103Step9_isCast d M N P) (IsCast.comp (kR103Step10_isCast d M N P) (IsCast.comp (kR103Step11_isCast d M N P) (IsCast.comp (kR103Step12_isCast d M N P) (IsCast.comp (kR103Step13_isCast d M N P) (IsCast.comp (kR103Step14_isCast d M N P) (IsCast.comp (kR103Step15_isCast d M N P) (IsCast.comp (kR103Step16_isCast d M N P) (IsCast.comp (kR103Step17_isCast d M N P) (IsCast.comp (kR103Step18_isCast d M N P) (kR103Step19_isCast d M N P))))))))))))))) (IsCast.comp (kR102Step7_isCast d M N P) (IsCast.comp (kR102Step8_isCast d M N P) (IsCast.comp (kR102Step9_isCast d M N P) (IsCast.comp (kR102Step10_isCast d M N P) (IsCast.comp (kR102Step11_isCast d M N P) (IsCast.comp (kR102Step12_isCast d M N P) (IsCast.comp (kR102Step13_isCast d M N P) (IsCast.comp (kR102Step14_isCast d M N P) (IsCast.comp (kR102Step15_isCast d M N P) (IsCast.comp (kR102Step16_isCast d M N P) (IsCast.comp (kR102Step17_isCast d M N P) (IsCast.comp (kR102Step18_isCast d M N P) (IsCast.comp (kR102Step19_isCast d M N P) (kR102Step20_isCast d M N P)))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
