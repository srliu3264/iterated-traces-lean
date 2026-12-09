import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortRows
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortFlat
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortL1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortL2
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortL3
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortL4
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSteps

/-!
# `rcL_blockSwap_eq_sort`: the block swap `β_ S' Q'` of the opened blocks is its engine route (G3 RESIDUES, 2026-10-31)

The hand cell `rcL_blockSwap` (BetaSwap: two coherences around the symmetry `β_ (rcL_Sopen) (rcL_Qopen)` of `B(I, I)`) equals the 44 engine
swaps `rcL_blockSwapOp` (BlockSwapSteps) carrying `Q' = E8 b' P C2` to the front of `S' = C1 M C5 E6 Eb Ca N Cc Ed b Ex`. Both are cast-conjugates
(`CastConj`, NecklaceSigma.Erase) of the sorted word `bssW` — the 44 interchangers `Σ_{qⱼ,sᵢ}` of `bssSortedSwap S' Q'` (BlockSwapSortGeneric) framed
by `L•_I ◁ (− ▷ R_I)`: the symmetry by `bss_castConj_braiding_sortedSwap` (part (A)), the engine route by the 44 per-step facts `bss_step<k>`
(BlockSwapSortL1 … L4: RESIDUES, T1OPEN, LEFT_HOLDER) glued along the flat letter chain `bssFlatSwap` (BlockSwapSortFlat, part (C)); the
square closes by `square_of_castConj`. The A-side leaf's proof-only module cites this theorem (`UNFOLD`, rcl_sideA_leaf_input.py).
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

/-- `S'` (BetaSwap's `rcL_Sopen`) as the chain of its eleven events `C1 M C5 E6 Eb Ca N Cc Ed b Ex`. -/
def bssChainS (d : TwoDualizableData A) (M N P : A ⟶ A) : Chain (unitObj B) (unitObj B) :=
  Chain.cons d.coev (Chain.cons (M ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (Chain.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (Chain.cons (N ⊗ₘ 𝟙 d.dual) (Chain.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (Chain.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (Chain.cons (braid A d.dual) (Chain.single d.ev))))))))))

theorem bssChainS_comp (d : TwoDualizableData A) (M N P : A ⟶ A) : (bssChainS d M N P).comp = rcL_Sopen d M N P := rfl

/-- `Q'` (`rcL_Qopen`) as the chain of its four events `E8 b' P C2`. -/
def bssChainQ (d : TwoDualizableData A) (M N P : A ⟶ A) : Chain (unitObj B) (unitObj B) :=
  Chain.cons d.evDual (Chain.cons (braid d.dual A) (Chain.cons (P ⊗ₘ 𝟙 d.dual) (Chain.single d.coevDual)))

theorem bssChainQ_comp (d : TwoDualizableData A) (M N P : A ⟶ A) : (bssChainQ d M N P).comp = rcL_Qopen d M N P := rfl

/-- **The sorted word of the left block swap**: `Q'`'s four events carried past `S'`'s eleven, first first, last first — the 44 letters
`Σ_{qⱼ,sᵢ}` in the order of `rcL_blockSwapOp`, framed by `L•_I ◁ (− ▷ R_I)`. -/
def bssW (d : TwoDualizableData A) (M N P : A ⟶ A) :
    lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ rcL_Sopen d M N P) ≫ ((bssChainQ d M N P).tr (unitObj B)).comp) ≫ runit (unitObj B) ⟶
      lunitInv (unitObj B) ≫ (((bssChainQ d M N P).tr (unitObj B)).comp ≫ (𝟙 (unitObj B) ⊗ₘ rcL_Sopen d M N P)) ≫ runit (unitObj B) :=
  lunitInv (unitObj B) ◁ ((bssSortedSwap (bssChainS d M N P) (bssChainQ d M N P)).hom ▷ runit (unitObj B))

/-- (A) at the left blocks: `rcL_blockSwap` (the coherences around `β_ S' Q'`) is a cast-conjugate of the sorted word. -/
theorem bss_castConj_W_blockSwap (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (bssW d M N P) (rcL_blockSwap d M N P).hom := by
  simp only [rcL_blockSwap, Iso.trans_hom]
  refine CastConj.comp_left ?_ (CastConj.comp_right (bss_castConj_braiding_sortedSwap (bssChainS d M N P) (bssChainQ d M N P)) ?_)
  · kit_closure
  · kit_closure

/-- (B)+(C): the engine route is a cast-conjugate of the flat letter chain — the 44 per-step facts glued, the casts of both sides peeled. -/
theorem bss_castConj_flat_blockSwapOp (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (bssFlatSwap (bssChainS d M N P) (bssChainQ d M N P) (lunitInv (unitObj B)) (runit (unitObj B))) (rcL_blockSwapOp d M N P).hom := by
  simp only [bssFlatSwap, bssFlatPass, bssChainQ, bssChainS, rcL_blockSwapOp, Iso.trans_hom, Category.assoc]
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step1 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step2 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step3 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step4 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step5 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step6 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step7 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step8 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step9 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step10 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step11 d M N P) (CastConj.trans (bss_wl_wr_wr _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step12_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step13_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step14_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step15_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step16_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step17_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step18_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step19_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step20_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step21_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) ?_
  refine CastConj.comp_left (bss_step22_isCast d M N P) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step23 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step24 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step25 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step26 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step27 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step28 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step29 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step30 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step31 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step32 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step33 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step34 d M N P) (CastConj.trans (bss_castConj_ctx_merge _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step35 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step36 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step37 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step38 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step39 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step40 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step41 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step42 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine CastConj.comp (CastConj.trans (bss_step43 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]))))) ?_
  repeat (refine bss_castConj_cast_left (IsCast.eqToHom _) ?_)
  refine bss_castConj_cast_right ?_ (CastConj.trans (bss_step44 d M N P) (CastConj.trans (TwoDualizableData.rcL_castConj_merge3 _ _ _ _ _) (CastConj.whiskerLeft_congr (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp]) (CastConj.whiskerRight_congr (CastConj.refl _) (by simp only [Category.assoc, Chain.tl, Chain.tr, Chain.comp])))))
  repeat first | exact IsCast.eqToHom _ | refine IsCast.comp (IsCast.eqToHom _) ?_

/-- (B)+(C): the engine route is a cast-conjugate of the sorted word. -/
theorem bss_castConj_W_blockSwapOp (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (bssW d M N P) (rcL_blockSwapOp d M N P).hom :=
  CastConj.trans (bss_castConj_flat_blockSwapOp d M N P) (bss_castConj_flatSwap_framed (bssChainS d M N P) (bssChainQ d M N P)).symm

/-- **The block swap is its engine route**: `β_ S' Q'` between the coherences equals the 44 swaps of `rcL_blockSwapOp` (G3's hand theorem for
the A-side leaf; the emitter's `UNFOLD` cites it). -/
theorem rcL_blockSwap_eq_sort (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcL_blockSwap d M N P).hom = (rcL_blockSwapOp d M N P).hom :=
  Cattrace.CastConj.square_of_castConj (bss_castConj_W_blockSwap d M N P) (bss_castConj_W_blockSwapOp d M N P)

end

end TwoDualizableData

end Cattrace
