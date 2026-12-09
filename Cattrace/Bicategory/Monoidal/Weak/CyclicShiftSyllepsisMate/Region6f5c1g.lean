import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1y
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a0P1

/-!
# Region 6f₅c₁g: rewrite B1.1 on the path — `cyclicShiftBHead₁ = cyclicShiftBHead₁₁`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; DESIGN57.md §7.6.P0 M-(B), P0_M_B_REGIONS.md B1.1;
`REMAINING_20261202.md`, block B1). With `bhTail_eq_src` (Region6f₅c₁f) the tail `Step₆ ≪≫ … ≪≫ Step₁₀` of `cyclicShiftBHead₁`:

* by the generic `blockReorderSrc_eq_tgt` and `blockReorderTgt_eq_win` (Region6f₅c₁x/y) is `cyclicShiftBHTailWin` of the window
  `cyclicShiftBWin₁₁Left` (`bhTail_eq_win_left`): Steps 8, 9 before Steps 6, 7, the Yang–Baxter cell of Step 6 and the kill of Step 10 gathered in the
  window (`bWinLeft_eq_cells`), Step 7 after it;
* hence, by RB's `bWin₁₁_left_eq_right` (BRK-K′ at `(R, S, S')` in the slot `R' ⊗ −`, Region6f₅c₁W), is `cyclicShiftBHTailWin` of
  `cyclicShiftBWin₁₁Right` (`bhTail_eq_win_right`).

`cyclicShiftBHead₁₁` is the head after B1.1: Steps 1–5, then `YB(S';S,R')`, `F`, the frames of Step 6, the window `[YBi(R;S',S) ; K(S',S)]`, `F`
(Step 7), the frames of `Word₅`; `bHead₁_eq₁₁ : cyclicShiftBHead₁ = cyclicShiftBHead₁₁`, `bPath₁_eq₁₁`. Mirror (BB): the letterwise mirror.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of the head with Steps 8, 9 first and the window `S'×S · a · (R×S · R×S' · S×S')` as one cell `W`. -/
def cyclicShiftBHTailWin (R R' S S' : B)
    (W : (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S' ≅ assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S') :
    cyclicShiftBHW₅ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    blockReorderWin (cyclicShiftBCSixA R R' S S') (cyclicShiftBCSevenA R R' S S') (cyclicShiftBCEight R R' S S') (cyclicShiftBCNineA R R' S S')
      (assocCounit (R' ⊗ R) S S') (braidInterchange R S' R' S).symm (cyclicShiftBCWinA R R' S S' W) (cyclicShiftBCTenA R R' S S') ≪⊗≫
    Iso.refl _

/-- The window as it stands on the path is the Yang–Baxter cell of Step 6 followed by the kill of Step 10. -/
theorem bWinLeft_eq_cells (R R' S S' : B) :
    cyclicShiftBCWinA R R' S S' (cyclicShiftBWin₁₁Left R R' S S') =
      Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S')) (cyclicShiftBCYbA R R' S S') ≪⊗≫
        whiskerRightIso (cyclicShiftBCKill R R' S S') (cyclicShiftBCFive₁ R R' S S' ≫ cyclicShiftBCFive₂ R R' S S') ≪⊗≫ Iso.refl _ := by
  ext
  simp only [cyclicShiftBCWinA, cyclicShiftBWin₁₁Left, cyclicShiftBCYbA, cyclicShiftBCKill, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Steps 8, 9 before Steps 6, 7; the Yang–Baxter cell of Step 6 and the kill of Step 10 in the window. -/
theorem bhTail_eq_win_left (R R' S S' : B) :
    cyclicShiftBHStep₆ R R' S S' ≪≫ cyclicShiftBHStep₇ R R' S S' ≪≫ cyclicShiftBHStep₈ R R' S S' ≪≫ cyclicShiftBHStep₉ R R' S S' ≪≫
        cyclicShiftBHStep₁₀ R R' S S' =
      cyclicShiftBHTailWin R R' S S' (cyclicShiftBWin₁₁Left R R' S S') := by
  rw [bhTail_eq_src, blockReorderSrc_eq_tgt,
    blockReorderTgt_eq_win _ _ _ _ _ _ _ _ _ (cyclicShiftBCWinA R R' S S' (cyclicShiftBWin₁₁Left R R' S S')) (bWinLeft_eq_cells R R' S S')]
  rfl

/-- **B1.1 on the tail.** The window rewritten by BRK-K′ at `(R, S, S')` in the slot `R' ⊗ −`. -/
theorem bhTail_eq_win_right (R R' S S' : B) :
    cyclicShiftBHStep₆ R R' S S' ≪≫ cyclicShiftBHStep₇ R R' S S' ≪≫ cyclicShiftBHStep₈ R R' S S' ≪≫ cyclicShiftBHStep₉ R R' S S' ≪≫
        cyclicShiftBHStep₁₀ R R' S S' =
      cyclicShiftBHTailWin R R' S S' (cyclicShiftBWin₁₁Right R R' S S') := by
  rw [bhTail_eq_win_left, bWin₁₁_left_eq_right]

/-- The head of the path after B1.1: Steps 1–5, then the reordered tail with the window `[YBi(R;S',S) ; K(S',S)]`. -/
def cyclicShiftBHead₁₁ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  cyclicShiftBHStep₁ R R' S S' ≪≫ cyclicShiftBHStep₂ R R' S S' ≪≫ cyclicShiftBHStep₃ R R' S S' ≪≫ cyclicShiftBHStep₄ R R' S S' ≪≫
    cyclicShiftBHStep₅ R R' S S' ≪≫ cyclicShiftBHTailWin R R' S S' (cyclicShiftBWin₁₁Right R R' S S')

/-- **B1.1.** `cyclicShiftBHead₁ = cyclicShiftBHead₁₁`. -/
theorem bHead₁_eq₁₁ (R R' S S' : B) : cyclicShiftBHead₁ R R' S S' = cyclicShiftBHead₁₁ R R' S S' := by
  unfold cyclicShiftBHead₁ cyclicShiftBHead₁₁
  rw [bhTail_eq_win_right]

/-- The path `P1` after B1.1. -/
theorem bPath₁_eq₁₁ (R R' S S' : B) : cyclicShiftBPath₁ R R' S S' = cyclicShiftBHead₁₁ R R' S S' ≪≫ cyclicShiftRedWord₅ R R' S S' := by
  unfold cyclicShiftBPath₁
  rw [bHead₁_eq₁₁]

end BraidedMonoidalBicategory
end Cattrace
