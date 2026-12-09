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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcL_sideB_leaf: the κ-square of the Σ step `rcLg1sBOpStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR3` (κ of the word before) and `kR4` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLg1sBOpStep4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sBOpStep4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sBOpStep4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sBOpStep4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sBOpStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sBOpStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sBOpStep4)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sBOpStep4))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('E8', 'Eb')` on the same word, the two cells spelled differently (own-step route: 5 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcLg1sBOpStep4_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcLg1sBOpStep4 d M N P).hom (RcLSideBLeaf.kR4Step1 d M N P).inv := by
  simp only [rcLg1sBOpStep4, kR4Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLg1sBOpStep4
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLg1sBOpStep4`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcLg1sBOpStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep4 d M N P).hom ≫ (RcLSideBLeaf.kR4C d M N P).hom = (RcLSideBLeaf.kR3C d M N P).hom := by
  simp only [kR3C, kR4C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR3C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcLg1sBOpStep4_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step2_isCast d M N P) (CastConj.cast_left (kR3Step3_isCast d M N P) (CastConj.comp_left (kR4Step3_isCast d M N P) (CastConj.comp_left (kR4Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step5_isCast d M N P) (CastConj.cast_left (kR3Step6_isCast d M N P) (CastConj.comp_left (kR4Step6_isCast d M N P) (CastConj.comp_left (kR4Step7_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step11_isCast d M N P) (CastConj.cast_left (kR3Step12_isCast d M N P) (CastConj.cast_left (kR3Step13_isCast d M N P) (CastConj.comp_left (kR4Step12_isCast d M N P) (CastConj.comp_left (kR4Step13_isCast d M N P) (CastConj.comp_left (kR4Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step15_isCast d M N P) (CastConj.cast_left (kR3Step16_isCast d M N P) (CastConj.comp_left (kR4Step16_isCast d M N P) (CastConj.comp_left (kR4Step17_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step18_isCast d M N P) (CastConj.cast_left (kR3Step19_isCast d M N P) (CastConj.cast_left (kR3Step20_isCast d M N P) (CastConj.cast_left (kR3Step21_isCast d M N P) (CastConj.comp_left (kR4Step19_isCast d M N P) (CastConj.comp_left (kR4Step20_isCast d M N P) (CastConj.comp_left (kR4Step21_isCast d M N P) (CastConj.comp_left (kR4Step22_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step23_isCast d M N P) (CastConj.cast_left (kR3Step24_isCast d M N P) (CastConj.cast_left (kR3Step25_isCast d M N P) (CastConj.cast_left (kR3Step26_isCast d M N P) (CastConj.cast_left (kR3Step27_isCast d M N P) (CastConj.cast_left (kR3Step28_isCast d M N P) (CastConj.cast_left (kR3Step29_isCast d M N P) (CastConj.comp_left (kR4Step24_isCast d M N P) (CastConj.comp_left (kR4Step25_isCast d M N P) (CastConj.comp_left (kR4Step26_isCast d M N P) (CastConj.comp_left (kR4Step27_isCast d M N P) (CastConj.comp_left (kR4Step28_isCast d M N P) (CastConj.comp_left (kR4Step29_isCast d M N P) (CastConj.comp_left (kR4Step30_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step31_isCast d M N P) (CastConj.cast_left (kR3Step32_isCast d M N P) (CastConj.comp_left (kR4Step32_isCast d M N P) (CastConj.comp_left (kR4Step33_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step34_isCast d M N P) (CastConj.cast_left (kR3Step35_isCast d M N P) (CastConj.cast_left (kR3Step36_isCast d M N P) (CastConj.cast_left (kR3Step37_isCast d M N P) (CastConj.cast_left (kR3Step38_isCast d M N P) (CastConj.comp_left (kR4Step35_isCast d M N P) (CastConj.comp_left (kR4Step36_isCast d M N P) (CastConj.comp_left (kR4Step37_isCast d M N P) (CastConj.comp_left (kR4Step38_isCast d M N P) (CastConj.comp_left (kR4Step39_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR4Step41_isCast d M N P) (IsCast.comp (kR4Step42_isCast d M N P) (IsCast.comp (kR4Step43_isCast d M N P) (IsCast.comp (kR4Step44_isCast d M N P) (IsCast.comp (kR4Step45_isCast d M N P) (IsCast.comp (kR4Step46_isCast d M N P) (kR4Step47_isCast d M N P)))))))) (IsCast.comp (kR3Step40_isCast d M N P) (IsCast.comp (kR3Step41_isCast d M N P) (IsCast.comp (kR3Step42_isCast d M N P) (IsCast.comp (kR3Step43_isCast d M N P) (IsCast.comp (kR3Step44_isCast d M N P) (IsCast.comp (kR3Step45_isCast d M N P) (kR3Step46_isCast d M N P)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
