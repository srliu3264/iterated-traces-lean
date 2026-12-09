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
# rcL_sideB_leaf: the κ-square of the Σ step `rcLg1sBOpStep26` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR25` (κ of the word before) and `kR26` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLg1sBOpStep26" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sBOpStep26) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sBOpStep26; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sBOpStep26; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sBOpStep26; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sBOpStep26; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sBOpStep26)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sBOpStep26))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('E8', 'M')` on the same word, the two cells spelled differently (own-step route: 7 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcLg1sBOpStep26_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcLg1sBOpStep26 d M N P).hom (RcLSideBLeaf.kR26Step1 d M N P).inv := by
  simp only [rcLg1sBOpStep26, kR26Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLg1sBOpStep26
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLg1sBOpStep26`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcLg1sBOpStep26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep26 d M N P).hom ≫ (RcLSideBLeaf.kR26C d M N P).hom = (RcLSideBLeaf.kR25C d M N P).hom := by
  simp only [kR25C, kR26C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR25C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcLg1sBOpStep26_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step2_isCast d M N P) (CastConj.cast_left (kR25Step3_isCast d M N P) (CastConj.comp_left (kR26Step3_isCast d M N P) (CastConj.comp_left (kR26Step4_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step7_isCast d M N P) (CastConj.cast_left (kR25Step8_isCast d M N P) (CastConj.cast_left (kR25Step9_isCast d M N P) (CastConj.cast_left (kR25Step10_isCast d M N P) (CastConj.cast_left (kR25Step11_isCast d M N P) (CastConj.cast_left (kR25Step12_isCast d M N P) (CastConj.cast_left (kR25Step13_isCast d M N P) (CastConj.comp_left (kR26Step8_isCast d M N P) (CastConj.comp_left (kR26Step9_isCast d M N P) (CastConj.comp_left (kR26Step10_isCast d M N P) (CastConj.comp_left (kR26Step11_isCast d M N P) (CastConj.comp_left (kR26Step12_isCast d M N P) (CastConj.comp_left (kR26Step13_isCast d M N P) (CastConj.comp_left (kR26Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step15_isCast d M N P) (CastConj.cast_left (kR25Step16_isCast d M N P) (CastConj.comp_left (kR26Step16_isCast d M N P) (CastConj.comp_left (kR26Step17_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step18_isCast d M N P) (CastConj.cast_left (kR25Step19_isCast d M N P) (CastConj.cast_left (kR25Step20_isCast d M N P) (CastConj.cast_left (kR25Step21_isCast d M N P) (CastConj.cast_left (kR25Step22_isCast d M N P) (CastConj.comp_left (kR26Step19_isCast d M N P) (CastConj.comp_left (kR26Step20_isCast d M N P) (CastConj.comp_left (kR26Step21_isCast d M N P) (CastConj.comp_left (kR26Step22_isCast d M N P) (CastConj.comp_left (kR26Step23_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR26Step25_isCast d M N P) (IsCast.comp (kR26Step26_isCast d M N P) (IsCast.comp (kR26Step27_isCast d M N P) (IsCast.comp (kR26Step28_isCast d M N P) (IsCast.comp (kR26Step29_isCast d M N P) (IsCast.comp (kR26Step30_isCast d M N P) (kR26Step31_isCast d M N P)))))))) (IsCast.comp (kR25Step24_isCast d M N P) (IsCast.comp (kR25Step25_isCast d M N P) (IsCast.comp (kR25Step26_isCast d M N P) (IsCast.comp (kR25Step27_isCast d M N P) (IsCast.comp (kR25Step28_isCast d M N P) (IsCast.comp (kR25Step29_isCast d M N P) (kR25Step30_isCast d M N P))))))))))))))))))))))))))))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
