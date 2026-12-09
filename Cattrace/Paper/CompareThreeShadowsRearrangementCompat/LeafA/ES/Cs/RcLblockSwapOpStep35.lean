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

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLblockSwapOpStep35` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR34` (κ of the word before) and `kR35` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLblockSwapOpStep35_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLblockSwapOpStep35 d M N P) := by
  unfold rcLblockSwapOpStep35
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcLblockSwapOpStep35 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kR34Word28 d M N P = RcLSideALeaf.kR35Word29 d M N P := rfl

syntax "cc_rcLblockSwapOpStep35" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLblockSwapOpStep35) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.merge_W; cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLblockSwapOpStep35; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLblockSwapOpStep35; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLblockSwapOpStep35; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLblockSwapOpStep35; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLblockSwapOpStep35)
      | (apply Cattrace.CastConj.comp_right; cc_rcLblockSwapOpStep35))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('N', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 9 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step1 d M N P).hom (RcLSideALeaf.kR35Step1 d M N P).hom := by
  have bR11 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR11.choose)]
  simp only [kR34Step1, kR35Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ca', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 8 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step2 d M N P).hom (RcLSideALeaf.kR35Step2 d M N P).hom := by
  have bR21 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR21.choose)]
  simp only [kR34Step2, kR35Step2, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('Eb', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step3 d M N P).hom (RcLSideALeaf.kR35Step3 d M N P).hom := by
  have bR31 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR31.choose)]
  simp only [kR34Step3, kR35Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('E6', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 6 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step4 d M N P).hom (RcLSideALeaf.kR35Step4 d M N P).hom := by
  have bR41 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR41.choose)]
  simp only [kR34Step4, kR35Step4, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('C5', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step5 d M N P).hom (RcLSideALeaf.kR35Step5 d M N P).hom := by
  have bR51 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR51.choose)]
  simp only [kR34Step5, kR35Step5, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('M', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 4 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step6 d M N P).hom (RcLSideALeaf.kR35Step6 d M N P).hom := by
  have bR61 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR61.choose)]
  simp only [kR34Step6, kR35Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('C1', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step7 d M N P).hom (RcLSideALeaf.kR35Step7 d M N P).hom := by
  have bR71 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR71.choose)]
  simp only [kR34Step7, kR35Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_8 of κ(w) against Σ_8 of the side: the same swap `('P', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step8 d M N P).hom (RcLSideALeaf.kR35Step8 d M N P).hom := by
  have bR81 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR81.choose)]
  simp only [kR34Step8, kR35Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('E8', 'Cc')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 0 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step10 d M N P).hom (RcLSideALeaf.kR35Step10 d M N P).hom := by
  have bR91 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (((assocInv d.dual A (A ⊗ d.dual)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ (assoc A d.dual (A ⊗ d.dual))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR91.choose)]
  simp only [kR34Step10, kR35Step10, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('P', 'C1')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step11 d M N P).hom (RcLSideALeaf.kR35Step11 d M N P).hom := by
  have bR101 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR101.choose)]
  simp only [kR34Step11, kR35Step11, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('E8', 'C1')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 1 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step13 d M N P).hom (RcLSideALeaf.kR35Step13 d M N P).hom := by
  have bR111 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR111.choose)]
  simp only [kR34Step13, kR35Step13, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 1 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('E6', 'Eb')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step14 d M N P).hom (RcLSideALeaf.kR35Step14 d M N P).hom := by
  have bR121 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR121.choose)]
  simp only [kR34Step14, kR35Step14, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_13 of κ(w) against Σ_13 of the side: the same swap `('M', 'C5')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head13 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step15 d M N P).hom (RcLSideALeaf.kR35Step15 d M N P).hom := by
  have bR131 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR131.choose)]
  simp only [kR34Step15, kR35Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_14 of κ(w) against Σ_14 of the side: the same swap `('P', 'C5')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 4 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head14 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step16 d M N P).hom (RcLSideALeaf.kR35Step16 d M N P).hom := by
  have bR141 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR141.choose)]
  simp only [kR34Step16, kR35Step16, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_15 of κ(w) against Σ_15 of the side: the same swap `('P', 'M')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head15 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step18 d M N P).hom (RcLSideALeaf.kR35Step18 d M N P).hom := by
  have bR151 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 d.dual))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR151.choose)]
  simp only [kR34Step18, kR35Step18, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_16 of κ(w) against Σ_16 of the side: the same swap `('Ca', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 9 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head16 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step20 d M N P).hom (RcLSideALeaf.kR35Step20 d M N P).hom := by
  have bR161 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR161.choose)]
  simp only [kR34Step20, kR35Step20, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 9 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_17 of κ(w) against Σ_17 of the side: the same swap `('E6', 'N')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 8 common layers peeled). -/
theorem castSq_rcLblockSwapOpStep35_head17 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kR34Step21 d M N P).hom (RcLSideALeaf.kR35Step21 d M N P).hom := by
  have bR171 : IsCastIso (sinkBottomPast d.coevDual (braid A d.dual)) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (braid A d.dual))) ≫ (assocInv A d.dual (d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ lunit (d.dual ⊗ A)) ≫ d.ev = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (braid A d.dual) ≫ d.ev := by
    rw [CastConj.comp_comp_congr_tail (bR171.choose)]
  simp only [kR34Step21, kR35Step21, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 8 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLblockSwapOpStep35
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLblockSwapOpStep35`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLblockSwapOpStep35 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLblockSwapOpStep35 d M N P).hom ≫ (RcLSideALeaf.kR35C d M N P).hom = (RcLSideALeaf.kR34C d M N P).hom ≫ eqToHom (castEnd_rcLblockSwapOpStep35 d M N P) := by
  simp only [kR34C, kR35C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR34C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLblockSwapOpStep35_isCast d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head1 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head2 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head3 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head4 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head5 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head6 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head7 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head8 d M N P) (CastConj.cast_left (kR34Step9_isCast d M N P) (CastConj.comp_left (kR35Step9_isCast d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head9 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head10 d M N P) (CastConj.cast_left (kR34Step12_isCast d M N P) (CastConj.comp_left (kR35Step12_isCast d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head11 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head12 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head13 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head14 d M N P) (CastConj.cast_left (kR34Step17_isCast d M N P) (CastConj.comp_left (kR35Step17_isCast d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head15 d M N P) (CastConj.cast_left (kR34Step19_isCast d M N P) (CastConj.comp_left (kR35Step19_isCast d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head16 d M N P) (CastConj.comp (castSq_rcLblockSwapOpStep35_head17 d M N P) (CastConj.cast_left (kR34Step22_isCast d M N P) (CastConj.comp_left (kR35Step22_isCast d M N P) (CastConj.comp_left (kR35Step23_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR34Step24_isCast d M N P) (CastConj.comp_left (kR35Step25_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kR34Step27_isCast d M N P) (CastConj.comp_left (kR35Step28_isCast d M N P) (CastConj.refl _))))))))))))))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
