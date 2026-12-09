import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s1c

/-!
# Region 6f₅s₁: the path after B1.1 as its segments (surgery of block B1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4e; DESIGN57.md §7.6.P0 M-(B),
P0_M_B_REGIONS.md block B1). Source: the derivation `p0/deriveB.out`, `p0/order_20261202.py` (the order of the rewrites, checked in the
crossing-word model).

Proof in words. `cyclicShiftBHead₁₁` is Steps 1–5 followed by `cyclicShiftBHTailWin (cyclicShiftBWin₁₁Right)` = `blockReorderWin` of the cores. (1) Its first
cell, `cyclicShiftBCEight` in the right context, is `cyclicShiftBJEightFr ≪≫ cyclicShiftBJTheta` (its nine cells; coherence). (2) Its cells 2–6
(`cyclicShiftBCNine`, the far move, `cyclicShiftBCSix`, the counit, the window) are `cyclicShiftBJPath₁` (coherence). (3) Its last two cells,
`cyclicShiftBCSeven` in context and `cyclicShiftBCTen`, followed by `cyclicShiftReduce₅Step1`, `Step2` of `cyclicShiftRedWord₅`, are
`cyclicShiftBJPath₂ ≪≫ cyclicShiftBJTenB`: split `cyclicShiftBCTen` after its tenth cell; its last nine cells act on the letters behind
`a_{S'⊗R',R,S}`, the three cells of `cyclicShiftReduce₅Step1`, `Step2` (`cyclicShiftFrameD`, the Yang–Baxter cell, the kill) on the letters in
front of it — ONE interchange (`whiskerIso_exchange_left_right`, Region6f3d2, on the two blocks as isos), coherence around it. (4)
`cyclicShiftBJPath₃ = cyclicShiftBJTenB ≪≫ cyclicShiftRedMiddle₅ ≪≫ cyclicShiftReduce₅Step6` by definition. Modules: one coherence proof per
item (the cost is the length of the words: name the untouched suffix of a chain as one definition).

Here: `bhTailWin_eq_segments`, `bjEight_eq_frames_theta` (Region6f₅s₁b) for (1), (2); `bjPath₂_eq_sevHead_redTail`, `bjTenTail_red_eq`
(Region6f₅s₁c) for (3); (4) by unfolding. Iso algebra only.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bPath₁₁_eq_segments (R R' S S' : B) :
    cyclicShiftBHead₁₁ R R' S S' ≪≫ cyclicShiftRedWord₅ R R' S S' =
      cyclicShiftBHStep₁ R R' S S' ≪≫ cyclicShiftBHStep₂ R R' S S' ≪≫ cyclicShiftBHStep₃ R R' S S' ≪≫ cyclicShiftBHStep₄ R R' S S' ≪≫
        cyclicShiftBHStep₅ R R' S S' ≪≫ cyclicShiftBJEightFr R R' S S' ≪≫ cyclicShiftBJTheta R R' S S' ≪≫ cyclicShiftBJPath₁ R R' S S' ≪≫
        cyclicShiftBJPath₂ R R' S S' ≪≫ cyclicShiftBJPath₃ R R' S S' := by
  have h : ∀ {Z : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R)} (X : cyclicShiftWord₅₂ R R' S S' ≅ Z),
      cyclicShiftBJTenTail R R' S S' ≪≫ cyclicShiftReduce₅Step1 R R' S S' ≪≫ cyclicShiftReduce₅Step2 R R' S S' ≪≫ X =
        cyclicShiftBJRedTail R R' S S' ≪≫ cyclicShiftBJTenB R R' S S' ≪≫ X := by
    intro Z X
    rw [← Iso.trans_assoc (cyclicShiftBJRedTail R R' S S'), ← bjTenTail_red_eq]
    simp only [Iso.trans_assoc]
  unfold cyclicShiftBHead₁₁ cyclicShiftRedWord₅ cyclicShiftBJPath₃
  rw [bhTailWin_eq_segments, bjEight_eq_frames_theta, bjPath₂_eq_sevHead_redTail]
  simp only [Iso.trans_assoc]
  rw [h]

end BraidedMonoidalBicategory
end Cattrace
