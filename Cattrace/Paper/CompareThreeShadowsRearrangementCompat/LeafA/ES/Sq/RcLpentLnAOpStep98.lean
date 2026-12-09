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
# rcL_sideA_leaf: the κ-square of the Σ step `rcLpentLnAOpStep98` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR143` (κ of the word before) and `kR144` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

syntax "cc_rcLpentLnAOpStep98" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLpentLnAOpStep98) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.merge_W; cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLpentLnAOpStep98; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLpentLnAOpStep98; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLpentLnAOpStep98; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLpentLnAOpStep98; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLpentLnAOpStep98)
      | (apply Cattrace.CastConj.comp_right; cc_rcLpentLnAOpStep98))

set_option maxHeartbeats 1000000 in
/-- The cancelling pair's head: the step against the inverse of κ(w′)'s swap back — the same swap `('C5', 'Ed')` on the same word, the two cells spelled differently (own-step route: 21 common layers peeled, the symm forms normalized, refl on the brick). -/
theorem castSq_rcLpentLnAOpStep98_cancel (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (rcLpentLnAOpStep98 d M N P).hom (RcLSideALeaf.kR144Step1 d M N P).inv := by
  simp only [rcLpentLnAOpStep98, kR144Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, MonoidalBicategory.tlComp₂₂_symm, Category.assoc]
  iterate 21 (refine CastConj.whiskerLeft _ ?_)
  try (refine CastConj.assoc_spelling₂' (CastConj.refl _) ?_)
  try cc_rcLpentLnAOpStep98
  all_goals first
      | exact CastConj.refl _
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the Σ step `rcLpentLnAOpStep98`** (engine kind `smart_swap`): κ(w′) undoes the step's swap after 0 cast step(s) (`CastConj.cancel_head`), the rest as usual. -/
@[reassoc]
theorem kapSq_rcLpentLnAOpStep98 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLpentLnAOpStep98 d M N P).hom ≫ (RcLSideALeaf.kR144C d M N P).hom = (RcLSideALeaf.kR143C d M N P).hom := by
  simp only [kR143C, kR144C, Iso.trans_hom]
  exact CastConj.square_of_castConj (W := (kR143C d M N P).hom) (CastConj.of_eq (CastConj.comp_left (IsCast.of_cancel₀ (castSq_rcLpentLnAOpStep98_cancel d M N P)) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR143Step2_isCast d M N P) (CastConj.cast_left (kR143Step3_isCast d M N P) (CastConj.cast_left (kR143Step4_isCast d M N P) (CastConj.comp_left (kR144Step3_isCast d M N P) (CastConj.comp_left (kR144Step4_isCast d M N P) (CastConj.comp_left (kR144Step5_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR143Step6_isCast d M N P) (CastConj.cast_left (kR143Step7_isCast d M N P) (CastConj.cast_left (kR143Step8_isCast d M N P) (CastConj.cast_left (kR143Step9_isCast d M N P) (CastConj.cast_left (kR143Step10_isCast d M N P) (CastConj.comp_left (kR144Step7_isCast d M N P) (CastConj.comp_left (kR144Step8_isCast d M N P) (CastConj.comp_left (kR144Step9_isCast d M N P) (CastConj.comp_left (kR144Step10_isCast d M N P) (CastConj.comp_left (kR144Step11_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.refl _))))))))))))))))))))) (by simp only [Category.assoc]; try rfl)) (CastConj.refl _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
