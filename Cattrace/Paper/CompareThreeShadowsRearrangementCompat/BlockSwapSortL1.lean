import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortRows
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjSlotPassTools
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# BlockSwapSortL1: part (B) of `rcL_blockSwap_eq_sort`, steps 1–11 (`E8 = d.evDual` carried past `S'`)

(G3 RESIDUES, 2026-10-31; BLOCKSWAP_BRIEF_*.md, SCOPE_BLOCKSWAP.md.) For engine step k (k = 1 … 11) the k-th letter of the sorted word
`bssSortedSwap S' Q'` (BlockSwapSortGeneric) — `Σ_{E8, sᵢ} = blockInterchange d.evDual sᵢ`, i = 12 − k — in its flat context
`lunitInv I ◁ ((PRE ◁ (Σ ▷ SUF)) ▷ runit I)` is a cast-conjugate of the engine cell `rcLblockSwapOpStep k`. Method (the same for every step):
the engine cell is `whiskerLeftIso^{i-1} ((α_).symm ≪≫ whiskerRightIso (brick) REST ≪≫ α_)`; the brick is its letter in its own frame
(`bss_castConj_srcBottomPast`, Rows; `castConj_sinkSrcSwapAbove` at the empty stacking (step 1, …CompatRight.BlockSwapSigma);
`bss_castConj_srcEmptyPast` for the top source (step 11)); the whisker layers of both sides merge into one left and one right context
(`CastConj.merge_θ`, `rcL_castConj_whisker_assoc`, `rcL_castConj_merge3`, `bss_wl_wr_wr`); the two contexts are equal 1-cells by the quasistrict
slides of `L•`, `a` and `R` (Rows' `bss_*_slide`, `topPairUnnest_src_eq_tgt`, `rcL_assoc_assocInv_cancel`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-- `θ ▷ (u ≫ v)` against `(θ ▷ u) ▷ v`, inside a left whisker (strict). -/
theorem bss_wl_wr_wr {P X Y Z Z' : B} (p : P ⟶ X) {s t : X ⟶ Y} (θ : s ⟶ t) (u : Y ⟶ Z) (v : Z ⟶ Z') :
    CastConj (p ◁ (θ ▷ (u ≫ v))) (p ◁ ((θ ▷ u) ▷ v)) :=
  CastConj.whiskerLeft p (rcL_castConj_whiskerRight_whiskerRight θ u v)

/-- `tensorRightComp` read as a splitting rule for `simp`: `(f ≫ g) ⊗ U = (f ⊗ U) ≫ (g ⊗ U)`. -/
theorem bss_tensorRightComp_split {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (s₁ ≫ s₂) ⊗ₘ 𝟙 W = (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) :=
  (bss_tensorRightComp_eq s₁ s₂ W).symm

/-- `tensorLeftComp` read as a splitting rule: `U ⊗ (f ≫ g) = (U ⊗ f) ≫ (U ⊗ g)`. -/
theorem bss_tensorLeftComp_split (X : B) {Y Z W : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) :
    𝟙 X ⊗ₘ (s₁ ≫ s₂) = (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) :=
  (bss_tensorLeftComp_eq X s₁ s₂).symm

/-- `L•` slides to the front of a whole chain: `(s₁ ≫ … ≫ sₙ) ≫ L•_Y = L•_X ≫ ((U ⊗ s₁) ≫ … ≫ (U ⊗ sₙ))`. -/
theorem bss_chain_lunitInv_slide : {X Y : B} → (c : Chain X Y) → c.comp ≫ lunitInv Y = lunitInv X ≫ (c.tl (unitObj B)).comp
  | _, _, .single g => bss_lunitInv_slide g
  | _, _, .cons g c => by
      show (g ≫ c.comp) ≫ lunitInv _ = lunitInv _ ≫ ((𝟙 (unitObj B) ⊗ₘ g) ≫ (c.tl (unitObj B)).comp)
      rw [Category.assoc, bss_chain_lunitInv_slide c, ← Category.assoc, bss_lunitInv_slide, Category.assoc]

/-- Step 1 (`E8` past `Ex` (sink and source at the empty stacking: `sinkSrcSwapAbove`).): the sorted letter `Σ_{E8,Ex}` against the engine cell `sinkSrcSwapAbove` (depth 10). -/
theorem bss_step1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (braid A d.dual))) ◁ ((blockInterchange d.evDual d.ev).hom ▷ (((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep1 d M N P).hom := by
  unfold rcLblockSwapOpStep1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (castConj_sinkSrcSwapAbove _ _) _) (IsCastIso.associator _ _ _))))))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _))))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _))))))))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (Chain.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (Chain.cons (N ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.single (braid A d.dual)))))))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 2 (`E8` past `b`.): the sorted letter `Σ_{E8,b}` against the engine cell `srcBottomPast` (depth 9). -/
theorem bss_step2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((blockInterchange d.evDual (braid A d.dual)).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep2 d M N P).hom := by
  unfold rcLblockSwapOpStep2
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _)))))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _)))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _)))))))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (Chain.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (Chain.cons (N ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.single (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 3 (`E8` past `Ed`.): the sorted letter `Σ_{E8,Ed}` against the engine cell `srcBottomPast` (depth 8). -/
theorem bss_step3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((blockInterchange d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep3 d M N P).hom := by
  unfold rcLblockSwapOpStep3
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _))))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _))))))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (Chain.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (Chain.cons (N ⊗ₘ 𝟙 d.dual) (Chain.single (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))))))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 4 (`E8` past `Cc`.): the sorted letter `Σ_{E8,Cc}` against the engine cell `srcBottomPast` (depth 7). -/
theorem bss_step4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (N ⊗ₘ 𝟙 d.dual))) ◁ ((blockInterchange d.evDual (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep4 d M N P).hom := by
  unfold rcLblockSwapOpStep4
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _)))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _)))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _)))))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (Chain.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (Chain.single (N ⊗ₘ 𝟙 d.dual))))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 5 (`E8` past `N`.): the sorted letter `Σ_{E8,N}` against the engine cell `srcBottomPast` (depth 6). -/
theorem bss_step5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ◁ ((blockInterchange d.evDual (N ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep5 d M N P).hom := by
  unfold rcLblockSwapOpStep5
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _))))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _))))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (Chain.single (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 6 (`E8` past `Ca`.): the sorted letter `Σ_{E8,Ca}` against the engine cell `srcBottomPast` (depth 5). -/
theorem bss_step6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ◁ ((blockInterchange d.evDual (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep6 d M N P).hom := by
  unfold rcLblockSwapOpStep6
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _)))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _)))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _)))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.single (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 7 (`E8` past `Eb`.): the sorted letter `Σ_{E8,Eb}` against the engine cell `srcBottomPast` (depth 4). -/
theorem bss_step7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ◁ ((blockInterchange d.evDual (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep7 d M N P).hom := by
  unfold rcLblockSwapOpStep7
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _))))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _))))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.single (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 8 (`E8` past `E6`.): the sorted letter `Σ_{E8,E6}` against the engine cell `srcBottomPast` (depth 3). -/
theorem bss_step8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ◁ ((blockInterchange d.evDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep8 d M N P).hom := by
  unfold rcLblockSwapOpStep8
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _)))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _)))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _)))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.single (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 9 (`E8` past `C5`.): the sorted letter `Σ_{E8,C5}` against the engine cell `srcBottomPast` (depth 2). -/
theorem bss_step9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ ((blockInterchange d.evDual (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep9 d M N P).hom := by
  unfold rcLblockSwapOpStep9
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _))))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _))) ?_
  refine CastConj.merge_θ ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.cons d.coev (Chain.single (M ⊗ₘ 𝟙 d.dual)))
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 10 (`E8` past `M`.): the sorted letter `Σ_{E8,M}` against the engine cell `srcBottomPast` (depth 1). -/
theorem bss_step10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev)) ◁ ((blockInterchange d.evDual (M ⊗ₘ 𝟙 d.dual)).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B))))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep10 d M N P).hom := by
  unfold rcLblockSwapOpStep10
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcBottomPast d.evDual _) _) (IsCastIso.associator _ _ _)))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (rcL_castConj_whisker_assoc _ _ _)) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (bss_wl_wr_wr _ _ _ _)) ?_
  refine CastConj.merge_θ ?_
  refine (rcL_castConj_merge3 _ _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr ?_ (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  · have h := bss_chain_lunitInv_slide (Chain.single d.coev)
    simp only [Chain.comp, Chain.tl, Category.assoc] at h ⊢
    exact h.symm
  · simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

/-- Step 11 (`E8` past `C1`.): the sorted letter `Σ_{E8,C1}` against the engine cell `srcEmptyPast` (depth 0). -/
theorem bss_step11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ (((blockInterchange d.evDual d.coev).hom ▷ ((𝟙 (d.dual ⊗ A) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (N ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (braid A d.dual)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)) ≫ (d.coevDual ⊗ₘ 𝟙 (unitObj B)))) ▷ runit (unitObj B)))
      (rcLblockSwapOpStep11 d M N P).hom := by
  unfold rcLblockSwapOpStep11
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine CastConj.trans (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.whiskerRight (bss_castConj_srcEmptyPast _ _) _) (IsCastIso.associator _ _ _))) ?_
  refine CastConj.trans (rcL_castConj_whisker_assoc _ _ _) ?_
  refine CastConj.trans (bss_wl_wr_wr _ _ _ _) ?_
  refine (bss_wl_wr_wr _ _ _ _).of_both ?_
  refine CastConj.whiskerLeft_congr rfl (CastConj.whiskerRight_congr (CastConj.refl _) ?_)
  simp only [Category.assoc, bss_assoc_nested_slide_assoc, topPairUnnest_src_eq_tgt, rcL_assoc_assocInv_cancel, bss_runit_slide, bss_tensorRightComp_split]

end

end TwoDualizableData

end Cattrace
