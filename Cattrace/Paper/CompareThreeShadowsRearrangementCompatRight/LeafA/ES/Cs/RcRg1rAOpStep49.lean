import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjG1rASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.SlotStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.Bridge
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeA.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjPentRnASteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.FrameOpen
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafChainCasts3
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafA.ES.KC.P55
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BoxPastStraddle
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# rcR_sideA_leaf: the κ-square of the cast step `rcRg1rAOpStep49` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL48` (κ of the word before) and `kL49` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideALeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The step is a cast (kit). -/
theorem rcRg1rAOpStep49_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcRg1rAOpStep49 d M N P) := by
  unfold rcRg1rAOpStep49
  kit_closure

/-- The two κ-runs end on the same word (up to crossing names). -/
theorem castEnd_rcRg1rAOpStep49 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcRSideALeaf.kL48Word15 d M N P = RcRSideALeaf.kL49Word14 d M N P := rfl

syntax "cc_rcRg1rAOpStep49" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcRg1rAOpStep49) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.merge_θ; cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.merge_W; cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcRg1rAOpStep49; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcRg1rAOpStep49; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcRg1rAOpStep49; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcRg1rAOpStep49; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcRg1rAOpStep49)
      | (apply Cattrace.CastConj.comp_right; cc_rcRg1rAOpStep49))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('E6', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 7 common layers peeled, the prefix region of 2/2 letters merged). -/
theorem castSq_rcRg1rAOpStep49_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step1 d M N P).hom (RcRSideALeaf.kL49Step1 d M N P).hom := by
  have bR11 : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))))) := by
    rw [CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (bR11.choose))]
    try simp only [Category.assoc]
  simp only [kL48Step1, kL49Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 1 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep49
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('a transposition straddles the pair', 'tpRcRg1rAOpStep49R2', 0, 7, 8); class C: the Σ cell is not a srcBottomPast carry). -/
theorem castSq_rcRg1rAOpStep49_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step2 d M N P).hom (RcRSideALeaf.kL49Step3 d M N P).hom := by
  unfold RcRSideALeaf.kL48Step2 RcRSideALeaf.kL49Step3
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  -- straddle (class C): the crossing stands before the pair in κ(w) and, carried past the pair, after it on the side; Step 2: `Ey` past `P`.
  have hT := (Word.transport_isCast (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.comp (Word.assocInv (Obj.atom (some A)) (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.atom (some d.dual))) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (none : Option B)))))).choose
  have hfar : (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) := by
    simpa only [Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id, Category.assoc] using hT.symm
  have hXc : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc d.dual A (d.dual ⊗ A))))) := by kit_closure
  have hXt : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) := by kit_closure
  have core := CastConj.blockInterchange_straddle_core_inv P hfar hXc hXt
  exact splice_cross _ _ _ (CastConj.tlComp₂₂_whisker A (CastConj.tlComp₂₂_whisker d.dual (τ := (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))))).symm) (σ := (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A)))))).symm) (core)))

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('N', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 5 common layers peeled). -/
theorem castSq_rcRg1rAOpStep49_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step5 d M N P).hom (RcRSideALeaf.kL49Step5 d M N P).hom := by
  have bR31 : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) := by
    kit_closure
  have hS : (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (bR31.choose)))]
  simp only [kL48Step5, kL49Step5, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 5 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep49
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('M', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 4 common layers peeled). -/
theorem castSq_rcRg1rAOpStep49_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step6 d M N P).hom (RcRSideALeaf.kL49Step6 d M N P).hom := by
  have bR41 : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (bR41.choose)))]
  simp only [kL48Step6, kL49Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 4 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep49
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('Eb', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled). -/
theorem castSq_rcRg1rAOpStep49_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step7 d M N P).hom (RcRSideALeaf.kL49Step7 d M N P).hom := by
  have bR51 : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) := by
    kit_closure
  have hS : (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (bR51.choose)))]
  simp only [kL48Step7, kL49Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep49
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('C1', 'Ey')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 2 common layers peeled). -/
theorem castSq_rcRg1rAOpStep49_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step8 d M N P).hom (RcRSideALeaf.kL49Step8 d M N P).hom := by
  have bR61 : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) := by
    kit_closure
  have hS : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (bR61.choose)))]
  simp only [kL48Step8, kL49Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 2 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep49
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('C1', 'Eb')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks) (local route: 3 common layers peeled). -/
theorem castSq_rcRg1rAOpStep49_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcRSideALeaf.kL48Step9 d M N P).hom (RcRSideALeaf.kL49Step9 d M N P).hom := by
  have bR71 : IsCastIso (blockInterchange P (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) := by
    kit_closure
  have hS : (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual = (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv A d.dual (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual := by
    rw [CastConj.comp_comp_congr_tail (CastConj.tlComp₂₂_src_eq_tgt A (CastConj.tlComp₂₂_src_eq_tgt d.dual (bR71.choose)))]
  simp only [kL48Step9, kL49Step9, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  try cc_rcRg1rAOpStep49
  all_goals first
      | (simpa only [Bicategory.Strict.assoc] using hS)
      | (simpa only [Bicategory.Strict.assoc] using hS.symm)
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcRg1rAOpStep49`** (engine kind `smart_swap`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcRg1rAOpStep49 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRg1rAOpStep49 d M N P).hom ≫ (RcRSideALeaf.kL49C d M N P).hom = (RcRSideALeaf.kL48C d M N P).hom ≫ eqToHom (castEnd_rcRg1rAOpStep49 d M N P) := by
  simp only [kL48C, kL49C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL48C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcRg1rAOpStep49_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head1 d M N P) (CastConj.comp_left (kL49Step2_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head2 d M N P) (CastConj.cast_left (kL48Step3_isCast d M N P) (CastConj.cast_left (kL48Step4_isCast d M N P) (CastConj.comp_left (kL49Step4_isCast d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head3 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head4 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head5 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head6 d M N P) (CastConj.comp (castSq_rcRg1rAOpStep49_head7 d M N P) (CastConj.cast_left (kL48Step10_isCast d M N P) (CastConj.cast_left (kL48Step11_isCast d M N P) (CastConj.comp_left (kL49Step10_isCast d M N P) (CastConj.comp (CastConj.refl _) (CastConj.cast_left (kL48Step13_isCast d M N P) (CastConj.cast_left (kL48Step14_isCast d M N P) (CastConj.comp_left (kL49Step12_isCast d M N P) (CastConj.comp_left (kL49Step13_isCast d M N P) (CastConj.refl _))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcRSideALeaf

end TwoDualizableData

end Cattrace
