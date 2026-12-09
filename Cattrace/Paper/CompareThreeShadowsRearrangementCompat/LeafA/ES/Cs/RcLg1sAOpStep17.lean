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
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SrcPastJump
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopCarry

/-!
# rcL_sideA_leaf: the κ-square of the cast step `rcLg1sAOpStep17` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kL16` (κ of the word before) and `kL17` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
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
theorem rcLg1sAOpStep17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcLg1sAOpStep17 d M N P) := by
  unfold rcLg1sAOpStep17
  kit_closure

/-! ### The end bridge: the step's move (`jump_under`) replayed on κ(w)'s end word, then the crossing moves/creations between the two end words (2 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLg1sAOpStep17Word0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kL16Word18 d M N P

/-- The word after step 1: `Cc, C1, E8, beta1, C5, cross_C5_u5, cross_C5_u8, Eb, M, N, P, E6, Ca, Ed, b, bp, Ex, C2`. -/
abbrev ceRcLg1sAOpStep17Word1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 1: `C5` jumps under `ccA`. -/
noncomputable def ceRcLg1sAOpStep17Step1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sAOpStep17Word0 d M N P ≅ ceRcLg1sAOpStep17Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev))) _ ≪≫ α_ _ _ _)))))

/-- The word after step 2: `Cc, C1, E8, C5, beta1, cross_C5_u5, cross_C5_u8, Eb, M, N, P, E6, Ca, Ed, b, bp, Ex, C2`. -/
abbrev ceRcLg1sAOpStep17Word2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.evDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.coevDual

/-- Step 2: `C5` past `beta1`. -/
noncomputable def ceRcLg1sAOpStep17Step2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sAOpStep17Word1 d M N P ≅ ceRcLg1sAOpStep17Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))))) _ ≪≫ α_ _ _ _))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sAOpStep17Step1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sAOpStep17Step1 d M N P) := by
  unfold ceRcLg1sAOpStep17Step1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sAOpStep17Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sAOpStep17Step2 d M N P) := by
  unfold ceRcLg1sAOpStep17Step2
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLg1sAOpStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideALeaf.kL16Word18 d M N P = RcLSideALeaf.kL17Word20 d M N P := by
  have e := (ceRcLg1sAOpStep17Step1_isCast d M N P).choose.trans ((ceRcLg1sAOpStep17Step2_isCast d M N P).choose)
  simp only [ceRcLg1sAOpStep17Word0, ceRcLg1sAOpStep17Word1, ceRcLg1sAOpStep17Word2, kL16Word18, kL17Word20, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

syntax "cc_rcLg1sAOpStep17" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| cc_rcLg1sAOpStep17) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.merge_θ; cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.merge_W; cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cc_rcLg1sAOpStep17; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cc_rcLg1sAOpStep17; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cc_rcLg1sAOpStep17; try (case hS => rfl))
      | (apply Cattrace.CastConj.assoc_spelling₂'; cc_rcLg1sAOpStep17; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.tlWhisk_congr; cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cc_rcLg1sAOpStep17)
      | (apply Cattrace.CastConj.comp_right; cc_rcLg1sAOpStep17))

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against Σ_1 of the side: the same swap `('Ex', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 9/10 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step1 d M N P).hom (RcLSideALeaf.kL17Step1 d M N P).hom := by
  have bR11 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (braid A d.dual) := by
    rw [CastConj.comp_congr_tail_jump (bR11.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step1, kL17Step1, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 8 (apply CastConj.merge_W)
  iterate 9 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_2 of κ(w) against Σ_2 of the side: the same swap `('Ed', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 7/8 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step3 d M N P).hom (RcLSideALeaf.kL17Step3 d M N P).hom := by
  have bR21 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) := by
    rw [CastConj.comp_congr_tail_jump (bR21.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step3, kL17Step3, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 7 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_3 of κ(w) against Σ_3 of the side: the same swap `('Ca', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 6/7 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head3 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step4 d M N P).hom (RcLSideALeaf.kL17Step4 d M N P).hom := by
  have bR31 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (bR31.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step4, kL17Step4, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_4 of κ(w) against Σ_4 of the side: the same swap `('E6', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 5/6 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head4 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step5 d M N P).hom (RcLSideALeaf.kL17Step5 d M N P).hom := by
  have bR41 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR41.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step5, kL17Step5, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 4 (apply CastConj.merge_W)
  iterate 5 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_5 of κ(w) against Σ_5 of the side: the same swap `('N', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 4/5 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head5 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step6 d M N P).hom (RcLSideALeaf.kL17Step6 d M N P).hom := by
  have bR51 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR51.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step6, kL17Step6, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 3 (apply CastConj.merge_W)
  iterate 4 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_6 of κ(w) against Σ_6 of the side: the same swap `('M', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 3/4 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head6 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step7 d M N P).hom (RcLSideALeaf.kL17Step7 d M N P).hom := by
  have bR61 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (bR61.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step7, kL17Step7, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 2 (apply CastConj.merge_W)
  iterate 3 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_7 of κ(w) against Σ_7 of the side: the same swap `('Eb', 'E8')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 2/3 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head7 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step8 d M N P).hom (RcLSideALeaf.kL17Step8 d M N P).hom := by
  have bR71 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have hP : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) := by
    rw [CastConj.comp_congr_tail_jump (bR71.choose)]
    try simp only [Category.assoc]
  simp only [kL16Step8, kL17Step8, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 1 (apply CastConj.merge_W)
  iterate 2 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_1 of κ(w) against the side's Σ_1 (class C, a jump at the pair): the source `E8` passes the jumped spelling of `C5` (on the side's word) with the 1 crossing(s) of its jumps after the pair, against the unjumped spelling (`CastConj.srcBottomPast_jump_right`: hE the jump bricks' 1-cell equation, hX the carry past the crossings is a cast by the source's own swap bricks, hS the tails; the roles swapped, `CastConj.symm`). -/
theorem castSq_rcLg1sAOpStep17_head8 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step10 d M N P).hom (RcLSideALeaf.kL17Step11 d M N P).hom := by
  have bCa1 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have bCb1 : IsCastIso (srcBottomPast d.evDual ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
    kit_closure
  have hE : (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))) = (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))) := by
    rw [bCa1.choose]
  have hX : IsCastIso (srcBottomPast d.evDual (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) := bCb1
  have hS : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ d.ev) ≫ runit A)) ≫ (braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual := by
    rw []
  apply CastConj.whiskerLeft_congr rfl
  apply CastConj.whiskerLeft_congr rfl
  apply CastConj.whiskerLeft_congr rfl
  exact (CastConj.srcBottomPast_jump_right d.evDual hE hX hS).symm

set_option maxHeartbeats 1000000 in
/-- Σ_9 of κ(w) against Σ_9 of the side: the same swap `('Ex', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 10/11 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head9 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step13 d M N P).hom (RcLSideALeaf.kL17Step15 d M N P).hom := by
  have bR9a1 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have bR9b1 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (braid A d.dual))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR9a1.choose))), CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR9b1.choose))).symm)]
    try simp only [Category.assoc]
  simp only [kL16Step13, kL17Step15, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 9 (apply CastConj.merge_W)
  iterate 10 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_10 of κ(w) against Σ_10 of the side: the same swap `('Ed', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 8/9 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head10 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step15 d M N P).hom (RcLSideALeaf.kL17Step17 d M N P).hom := by
  have bR10a1 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have bR10b1 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR10a1.choose))), CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR10b1.choose))).symm)]
    try simp only [Category.assoc]
  simp only [kL16Step15, kL17Step17, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 7 (apply CastConj.merge_W)
  iterate 8 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_11 of κ(w) against Σ_11 of the side: the same swap `('Ca', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 7/8 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head11 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step16 d M N P).hom (RcLSideALeaf.kL17Step18 d M N P).hom := by
  have bR11a1 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have bR11b1 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR11a1.choose))), CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR11b1.choose))).symm)]
    try simp only [Category.assoc]
  simp only [kL16Step16, kL17Step18, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 6 (apply CastConj.merge_W)
  iterate 7 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

set_option maxHeartbeats 1000000 in
/-- Σ_12 of κ(w) against Σ_12 of the side: the same swap `('E6', 'P')` on two spellings of the word (EQUAL: prefix/suffix 1-cells equal by the transposition bricks, virtual jumps included) (local route: 3 common layers peeled, the prefix region of 6/7 letters merged). -/
theorem castSq_rcLg1sAOpStep17_head12 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideALeaf.kL16Step17 d M N P).hom (RcLSideALeaf.kL17Step19 d M N P).hom := by
  have bR12a1 : IsCastIso (jumpUnderStrand A (d.dual ⊗ (A ⊗ d.dual)) d.coev) := by
    kit_closure
  have bR12b1 : IsCastIso (srcBottomPast d.coev ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual))))) := by
    kit_closure
  have hP : (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) = (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv A d.dual (A ⊗ d.dual)) ≫ ((braid (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (assoc A d.dual (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assocInv (A ⊗ d.dual) A (d.dual ⊗ (A ⊗ d.dual))) ≫ (((braid (A ⊗ d.dual) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assoc A (A ⊗ d.dual) (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ ((assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual))) ≫ ((assocInv (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))))))) ≫ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))))))))) := by
    rw [CastConj.comp_congr_tail_jump (CastConj.tlComp₁₂_src_eq_tgt d.dual (CastConj.tlComp₁₂_src_eq_tgt A (bR12a1.choose))), CastConj.comp_comp_congr_tail ((CastConj.tlComp₂₂_src_eq_tgt d.dual (CastConj.tlComp₂₂_src_eq_tgt A (bR12b1.choose))).symm)]
    try simp only [Category.assoc]
  simp only [kL16Step17, kL17Step19, Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
  iterate 3 (refine CastConj.whiskerLeft _ ?_)
  iterate 5 (apply CastConj.merge_W)
  iterate 6 (apply CastConj.merge_θ)
  refine CastConj.whiskerLeft_eq_W (by simpa only [Category.assoc] using hP.symm) ?_
  try (refine CastConj.whiskerLeft _ ?_)
  try cc_rcLg1sAOpStep17
  all_goals first
      | exact IsCast.eqToHom _
      | kit_closure
      | (simp only [Category.assoc])
      | rfl

/-- **κ-square of the cast step `rcLg1sAOpStep17`** (engine kind `jump_under`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sAOpStep17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sAOpStep17 d M N P).hom ≫ (RcLSideALeaf.kL17C d M N P).hom = (RcLSideALeaf.kL16C d M N P).hom ≫ eqToHom (castEnd_rcLg1sAOpStep17 d M N P) := by
  simp only [kL16C, kL17C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kL16C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (rcLg1sAOpStep17_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head1 d M N P) (CastConj.cast_left (kL16Step2_isCast d M N P) (CastConj.comp_left (kL17Step2_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head2 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head3 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head4 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head5 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head6 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head7 d M N P) (CastConj.cast_left (kL16Step9_isCast d M N P) (CastConj.comp_left (kL17Step9_isCast d M N P) (CastConj.comp_left (kL17Step10_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head8 d M N P) (CastConj.cast_left (kL16Step11_isCast d M N P) (CastConj.cast_left (kL16Step12_isCast d M N P) (CastConj.comp_left (kL17Step12_isCast d M N P) (CastConj.comp_left (kL17Step13_isCast d M N P) (CastConj.comp_left (kL17Step14_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head9 d M N P) (CastConj.cast_left (kL16Step14_isCast d M N P) (CastConj.comp_left (kL17Step16_isCast d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head10 d M N P) (CastConj.comp (castSq_rcLg1sAOpStep17_head11 d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLg1sAOpStep17_head12 d M N P) (kL17Step20_isCast d M N P)) (kL16Step18_isCast d M N P)))))))))))))))))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideALeaf

end TwoDualizableData

end Cattrace
