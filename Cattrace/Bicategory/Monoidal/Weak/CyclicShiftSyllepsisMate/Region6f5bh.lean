import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5b0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5bhcq

/-!
# Region 6f₅bh: the head of the cut — block B0 (STATEMENT STUB; the cut of block B0 + J1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4f; the loan note
`BRIEF_6F5B_20261202.md` has the cells, the words and the engine patterns).

Cells. Left: `cyclicShiftPPrimeNF` (RB2, Region6f₅a: the fourteen named cells of `cyclicShiftPPrimeCoreNF` behind the letters of the `f'`-block
and `a_{S,R',R⊗S'}`), `cyclicShiftSixHead` (the first eleven cells of `cyclicShiftSixV3`: `cyclicShiftFPartFrame`, `slideC1Head S R S' R'`,
`cyclicShiftA2Open`, `cyclicShiftA1Far` (the far move `braidInterchange R S' S R'`), `cyclicShiftA2Unfuse`, `cyclicShiftA4Mid`,
`tensorRightIso₆₆ (breenFramedIsoMirror R S R') S'`, a counit, the kill `whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis R S)) S'`,
a unit inverted), `cyclicShiftBKFrame`. Right: Steps 1–7 of `cyclicShiftBHead₁`.

Moves. Left: `U(S,R')`, `U(S,R)` (block form, inside `strandSlideAssocUnkillBlock S S' R' R`), `Y1`, the far move `braidInterchange R' S S' R`
(both in `strandSlideWhiskerRight S R' S' R`), the far move `(braidInterchange S R R' S').symm`, `Y2 = tensorLeftIso₆₆ R' (breenFramedIsoMirror
S R S').symm` (both in `strandSlideWhiskerLeft S R' R S'`), `F@1`, `YB(R;S,R')`, the kill of `R×S · S×R`. Right: `U(S,R')`, `Y1`,
`(braidInterchange S R R' S').symm`, `braidInterchange R S' S R'`, `YB(R;S,R')`, `tensorLeftIso₆₆ R' (breenFramedIsoMirror R S S')`,
`(braidInterchange R' R S' S).symm`.

Proof in words (block B0, P0_M_B_REGIONS.md; every rewrite is a landed brick). (0) The closing `(strandBlockOpenR S R' R S')⁻¹` of the normal
form followed by `slideC1Head S R S' R'` is `slideBoundaryEA S R' R S'` after one exchange with `cyclicShiftFPartFrame`; by
`slideBoundaryEA_eq_NF S R' R S'` no closed block crossing is left. (1) FN-U: the block un-kill `(whiskerLeftEquivCounit (S' ⊗ R') (syllepsis S
R)).symm` and the far move `braidInterchange R' S S' R` are the left side of `braid_kill_through_interchange_right_eq S R R' S'` read inverted;
its right side is the un-kill `(whiskerLeftEquivCounit (R' ⊗ S') (syllepsis S R)).symm` in front of `b_{R',S'} ⊗ 𝟙` and the far move
`(braidInterchange R' R S' S).symm` — the far move of Step 7. (2) KYB-U: that un-kill in its nested form (SL-L,
`whiskerLeftEquivCounit_block_assoc_eq`) with `Y2` is the left side of `braid_kill_through_yangBaxter_eq_tensorLeft R' S R S'` read inverted;
its right side has the Yang–Baxter cell of Step 6. (3) The un-kill, now in the slot of the kill of `cyclicShiftSixHead` (SL-mid,
`whiskerEquivCounit_mid_eq` or LA2's `whiskerEquivCounit_mid_assocInv_eq`), meets it: `syllepsis_zigzag_after_*_eq_refl R S`. Between the
rewrites: exchanges (B0.1, B0.3, B0.4, B0.6, B0.7). (4) What is left has the seven moves of Steps 1–7 in their order: a frame junction.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bkHead_eq_steps (R R' S S' : B) :
    cyclicShiftPPrimeNF R R' S S' ≪≫ cyclicShiftSixHead R R' S S' ≪≫ cyclicShiftBKFrame R R' S S' =
      cyclicShiftBHStep₁ R R' S S' ≪≫ cyclicShiftBHStep₂ R R' S S' ≪≫ cyclicShiftBHStep₃ R R' S S' ≪≫ cyclicShiftBHStep₄ R R' S S' ≪≫
        cyclicShiftBHStep₅ R R' S S' ≪≫ cyclicShiftBHStep₆ R R' S S' ≪≫ cyclicShiftBHStep₇ R R' S S' := by
  have hl := bkHead_left_bridge R R' S S'
  have hr := bkHead_right_bridge R R' S S'
  rw [bkHead_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
