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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SrcPastJump
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkPastSlide
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLg1sAOpStep19` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL18` (κ of the word before) and `kL19` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcLg1sAOpStep19_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sAOpStep19 d M N P) := by
  unfold rcLg1sAOpStep19
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLg1sAOpStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL18Word19 d M N P = RcLSideALeaf.kL19Word18 d M N P := rfl

syntax "cc_rcLg1sAOpStep19" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sAOpStep19) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sAOpStep19; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sAOpStep19; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sAOpStep19; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sAOpStep19; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sAOpStep19)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sAOpStep19))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ex', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 10/10 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step1 d M N P).hom (RcLSideALeaf.kL19Step1 d M N P).hom := by
  have bR11 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) := by
    rw [CastConj.comp_comp_congr_tail (bR11.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step1, kL19Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 9 (apply CastConj.merge_W)
  iterate 9 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ed', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 8/8 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step3 d M N P).hom (RcLSideALeaf.kL19Step3 d M N P).hom := by
  have bR21 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) := by
    rw [CastConj.comp_comp_congr_tail (bR21.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step3, kL19Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 7 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('Ca', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 7/7 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step4 d M N P).hom (RcLSideALeaf.kL19Step4 d M N P).hom := by
  have bR31 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) := by
    rw [CastConj.comp_comp_congr_tail (bR31.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step4, kL19Step4, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('E6', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 6/6 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step5 d M N P).hom (RcLSideALeaf.kL19Step5 d M N P).hom := by
  have bR41 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) := by
    rw [CastConj.comp_comp_congr_tail (bR41.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step5, kL19Step5, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 5 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('N', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 5/5 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step6 d M N P).hom (RcLSideALeaf.kL19Step6 d M N P).hom := by
  have bR51 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) := by
    rw [CastConj.comp_comp_congr_tail (bR51.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step6, kL19Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('M', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 4/4 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step7 d M N P).hom (RcLSideALeaf.kL19Step7 d M N P).hom := by
  have bR61 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_comp_congr_tail (bR61.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step7, kL19Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Eb', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled, the prefix region of 3/3 letters merged). -/
theorem castSq_rcLg1sAOpStep19_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step8 d M N P).hom (RcLSideALeaf.kL19Step8 d M N P).hom := by
  have bR71 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ ((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual)))) ≫ (assocInv A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc (A ⊗ d.dual) (A ⊗ d.dual) (A ⊗ d.dual)) ≫ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) := by
    rw [CastConj.comp_comp_congr_tail (bR71.choose)]
    try simp only [Category.assoc]
  simp only [kL18Step8, kL19Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep19
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_8: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcLg1sAOpStep19R8', 0, 2, 3); class C: class C: a swap not of the source: C5 beta1). -/
theorem castSq_rcLg1sAOpStep19_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL18Step10 d M N P).hom (RcLSideALeaf.kL19Step11 d M N P).hom := by
  -- class C ("a transposition straddles the pair"): the crossing Y of the two bundles (A ⊗ D) stands before the pair (C5, E8) on κ(w) and,
  -- carried under the two inserted pairs, after it on the side; the two cells are the same `srcBottomPast d.evDual k`. The SOURCE straddle,
  -- built like SinkPastSlide's `sinkBottomPast_straddle`: `srcBottomPast_comp` splits the carry past `Y ≫ k` (= `k ≫ (𝟙 A ⊗ 𝟙 D ⊗ Y)`, the
  -- insertion commuting with the crossing above it, itself the `.choose` of the cast `srcBottomPast d.coev Y`) into the carry past `k` whiskered
  -- by the crossing on either side, the carries past the crossing being casts; `splice_cross` puts the core into the α_ sandwich.
  have hY : IsCastIso (srcBottomPast d.evDual ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hYt : IsCastIso (srcBottomPast d.evDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))))) := by
    kit_closure
  have hC : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hfar := hC.choose
  have cl : CastConj (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ◁
      (srcBottomPast d.evDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).hom)
      (srcBottomPast d.evDual (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫
        (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).hom := by
    rw [Cattrace.srcBottomPast_comp d.evDual ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))), Iso.trans_hom, squarePaste_hom, Bicategory.whiskerLeftIso_hom]
    refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))
    refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
    exact CastConj.comp_right (CastConj.refl _)
      (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight hY _) (IsCastIso.associator _ _ _)))
  have cr : CastConj ((srcBottomPast d.evDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).hom ▷
      (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))))
      (srcBottomPast d.evDual ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))).hom := by
    rw [Cattrace.srcBottomPast_comp d.evDual (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))), Iso.trans_hom, squarePaste_hom, Bicategory.whiskerLeftIso_hom]
    refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)))
    refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ hYt) ?_
    refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
    exact CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)
  have cg : CastConj (srcBottomPast d.evDual (((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))) ≫
        (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))).hom
      (srcBottomPast d.evDual ((lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))).hom := by
    rw [hfar]; exact CastConj.refl _
  have core := CastConj.of_both (cg.trans cl).symm cr.symm
  unfold RcLSideALeaf.kL18Step10 RcLSideALeaf.kL19Step11
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact splice_cross _ _ _ core

/-- **κ-square of the cast step `rcLg1sAOpStep19`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sAOpStep19 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep19 d M N P).hom ≫ (RcLSideALeaf.kL19C d M N P).hom = (RcLSideALeaf.kL18C d M N P).hom ≫ eqToHom (castEnd_rcLg1sAOpStep19 d M N P) := by
  simp only [kL18C, kL19C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL18C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sAOpStep19_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head1 d M N P) (CastConj.cast_left (kL18Step2_isCast d M N P) (CastConj.comp_left (kL19Step2_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head2 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head3 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head4 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head5 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head6 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head7 d M N P) (CastConj.cast_left (kL18Step9_isCast d M N P) (CastConj.comp_left (kL19Step9_isCast d M N P) (CastConj.comp_left (kL19Step10_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep19_head8 d M N P) (CastConj.cast_left (kL18Step11_isCast d M N P) (CastConj.cast_left (kL18Step12_isCast d M N P) (CastConj.cast_left (kL18Step13_isCast d M N P) (CastConj.comp_left (kL19Step12_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL18Step15_isCast d M N P) (CastConj.comp_left (kL19Step14_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (kL19Step18_isCast d M N P)) (kL18Step19_isCast d M N P))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
