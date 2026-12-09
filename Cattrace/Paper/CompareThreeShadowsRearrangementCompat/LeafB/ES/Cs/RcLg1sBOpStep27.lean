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
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep27` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR26` (κ of the word before) and `kR27` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLg1sBOpStep27_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sBOpStep27 d M N P) := by
  unfold rcLg1sBOpStep27
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLg1sBOpStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR26Word31 d M N P = RcLSideBLeaf.kR27Word32 d M N P := rfl

/-- **κ-square of the cast step `rcLg1sBOpStep27`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep27 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep27 d M N P).hom ≫ (RcLSideBLeaf.kR27C d M N P).hom = (RcLSideBLeaf.kR26C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep27 d M N P) := by
  simp only [kR26C, kR27C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR26C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sBOpStep27_isCast d M N P) (CastConj.comp_left (kR27Step1_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR26Step3_isCast d M N P) (CastConj.cast_left (kR26Step4_isCast d M N P) (CastConj.comp_left (kR27Step4_isCast d M N P) (CastConj.comp_left (kR27Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR26Step8_isCast d M N P) (CastConj.cast_left (kR26Step9_isCast d M N P) (CastConj.cast_left (kR26Step10_isCast d M N P) (CastConj.cast_left (kR26Step11_isCast d M N P) (CastConj.cast_left (kR26Step12_isCast d M N P) (CastConj.cast_left (kR26Step13_isCast d M N P) (CastConj.cast_left (kR26Step14_isCast d M N P) (CastConj.comp_left (kR27Step9_isCast d M N P) (CastConj.comp_left (kR27Step10_isCast d M N P) (CastConj.comp_left (kR27Step11_isCast d M N P) (CastConj.comp_left (kR27Step12_isCast d M N P) (CastConj.comp_left (kR27Step13_isCast d M N P) (CastConj.comp_left (kR27Step14_isCast d M N P) (CastConj.comp_left (kR27Step15_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR26Step16_isCast d M N P) (CastConj.cast_left (kR26Step17_isCast d M N P) (CastConj.comp_left (kR27Step17_isCast d M N P) (CastConj.comp_left (kR27Step18_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR26Step19_isCast d M N P) (CastConj.cast_left (kR26Step20_isCast d M N P) (CastConj.cast_left (kR26Step21_isCast d M N P) (CastConj.cast_left (kR26Step22_isCast d M N P) (CastConj.cast_left (kR26Step23_isCast d M N P) (CastConj.comp_left (kR27Step20_isCast d M N P) (CastConj.comp_left (kR27Step21_isCast d M N P) (CastConj.comp_left (kR27Step22_isCast d M N P) (CastConj.comp_left (kR27Step23_isCast d M N P) (CastConj.comp_left (kR27Step24_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR27Step26_isCast d M N P) (IsCast.comp (kR27Step27_isCast d M N P) (IsCast.comp (kR27Step28_isCast d M N P) (IsCast.comp (kR27Step29_isCast d M N P) (IsCast.comp (kR27Step30_isCast d M N P) (IsCast.comp (kR27Step31_isCast d M N P) (kR27Step32_isCast d M N P)))))))) (IsCast.comp (kR26Step25_isCast d M N P) (IsCast.comp (kR26Step26_isCast d M N P) (IsCast.comp (kR26Step27_isCast d M N P) (IsCast.comp (kR26Step28_isCast d M N P) (IsCast.comp (kR26Step29_isCast d M N P) (IsCast.comp (kR26Step30_isCast d M N P) (kR26Step31_isCast d M N P))))))))))))))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
