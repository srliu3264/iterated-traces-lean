import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeASlotSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeAPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnASteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafA.ES.KC.P84
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.CastCancel

/-!
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep26` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR25` (κ of the word before) and `kR26` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

syntax "cc_rcLblockSwapOpStep26" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLblockSwapOpStep26) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.merge_W; cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLblockSwapOpStep26; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLblockSwapOpStep26; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLblockSwapOpStep26; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLblockSwapOpStep26; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLblockSwapOpStep26)
      | (apply Cattrace.CastConj.comp_right; cc_rcLblockSwapOpStep26))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('Cc', 'P')` on the same word, the two cells spelled differently (own-step route: 9 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcLblockSwapOpStep26_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcLblockSwapOpStep26 d M N P).hom (RcLSideALeaf.kR26Step1 d M N P).inv := by
  simp only [rcLblockSwapOpStep26, kR26Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 9 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLblockSwapOpStep26
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLblockSwapOpStep26`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep26 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep26 d M N P).hom ≫ (RcLSideALeaf.kR26C d M N P).hom = (RcLSideALeaf.kR25C d M N P).hom := by
  simp only [kR25C, kR26C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR25C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcLblockSwapOpStep26_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step8_isCast d M N P) (CastConj.comp_left (kR26Step9_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step10_isCast d M N P) (CastConj.comp_left (kR26Step11_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step14_isCast d M N P) (CastConj.cast_left (kR25Step15_isCast d M N P) (CastConj.comp_left (kR26Step15_isCast d M N P) (CastConj.comp_left (kR26Step16_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR25Step20_isCast d M N P) (CastConj.comp_left (kR26Step21_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (kR26Step23_isCast d M N P) (kR26Step24_isCast d M N P))) (IsCast.comp (kR25Step22_isCast d M N P) (kR25Step23_isCast d M N P))))))))))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
