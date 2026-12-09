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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLblockSwapOpStep4` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR3` (κ of the word before) and `kR4` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLblockSwapOpStep4" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLblockSwapOpStep4) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.merge_W; cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLblockSwapOpStep4; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLblockSwapOpStep4; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLblockSwapOpStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLblockSwapOpStep4; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLblockSwapOpStep4)
      | (apply Cattrace.CastConj.comp_right; cc_rcLblockSwapOpStep4))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('Cc', 'E8')` on the same word, the two cells spelled differently (own-step route: 7 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcLblockSwapOpStep4_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcLblockSwapOpStep4 d M N P).hom (RcLSideALeaf.kR4Step1 d M N P).inv := by
  simp only [rcLblockSwapOpStep4, kR4Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLblockSwapOpStep4
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLblockSwapOpStep4`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcLblockSwapOpStep4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep4 d M N P).hom ≫ (RcLSideALeaf.kR4C d M N P).hom = (RcLSideALeaf.kR3C d M N P).hom := by
  simp only [kR3C, kR4C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR3C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcLblockSwapOpStep4_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step18_isCast d M N P) (CastConj.comp_left (kR4Step19_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step20_isCast d M N P) (CastConj.comp_left (kR4Step21_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR3Step24_isCast d M N P) (CastConj.comp_left (kR4Step25_isCast d M N P) (CastConj.refl _))))))))))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
