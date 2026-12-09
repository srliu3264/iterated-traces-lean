import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5jd0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickDoubleKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s4q

/-!
# Region 6f₅s₄: the second half: Y1 to the end, the double kill, the first two moves of Reduce₀ to the front (STATEMENT; surgery of block B1)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4e; DESIGN57.md §7.6.P0 M-(B),
P0_M_B_REGIONS.md block B1). Source: the derivation `p0/deriveB.out`, `p0/order_20261202.py` (the order of the rewrites, checked in the
crossing-word model).

Proof in words. Cells on the left: Step 1 = the pair opened (`cyclicShiftBPairOpen` under `cyclicShiftOpenWord₀`) and four frame cells on the pair; Step 2 =
`Y1` (`tensorRightIso₆₆ (breenFramedIsoMirror S R' S').symm R`); `cyclicShiftBJCFrameCore` in its right context (six frame cells on `S'×S`, `R×S`;
`cyclicShiftFrameA`, the Yang–Baxter cell `YBi(R;S',R')`, `a•` passes `S'×R'`); `cyclicShiftBJLastTail` (three slides, `θ′`);
`cyclicShiftBJKills` (ten cells). (1) `Y1` acts on the six letters behind the letters of the core and of the three slides: move it behind the
three slides (interchange; the core has no right context for this), in front of `θ′`. (2) `Y1`, `θ′` and the first four cells of
`cyclicShiftBJKills` are the LEFT side of `braid_double_kill_through_yangBaxter_eq_tensorRight S' S R' R` in context (coherence); rewrite to its
RIGHT side: the kill `whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R`, the unit pair of `a_{S,S',R'} ⊗ R` removed, the
kill `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' S) R') R`, a counit. (3) The first of these kills acts on the two letters
`((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)`, `((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)` behind the block, untouched by the three slides: move it in front of them
(interchange); with the last two cells of the core it is `cyclicShiftReduce₀Step1`, `Step2` in the context of the pair (their four cells:
`cyclicShiftFrameA`, the Yang–Baxter cell, `assocInvNat (𝟙 S) (braid S' R') (𝟙 R)`, the kill). (4) These four cells act on letters disjoint
from the pair's four frame cells and from the six frame cells of the core: move them to the front (interchanges) — the left side is now
`cyclicShiftBJPairHead`, then the pair's frame, the six frame cells, `strandSlideAssoc R S S' R'`, `strandSlideWhiskerRight R S' S R'`
(= `cyclicShiftBJDPath₁`), then `strandSlideAssocInv R S' S R'`, the unit pair, the kill, the counit and the last six cells of
`cyclicShiftBJKills` (= `cyclicShiftBJDPath₂`); coherence. Four interchanges, each stated once on abstract letters, one coherence proof
between two of them.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem bjSecond_eq_pair_reduce (R R' S S' : B) :
    cyclicShiftBHStep₁ R R' S S' ≪≫ cyclicShiftBHStep₂ R R' S S' ≪≫ cyclicShiftBJCFrame R R' S S' ≪≫ cyclicShiftBJLastTail R R' S S' ≪≫
        cyclicShiftBJKills R R' S S' =
      cyclicShiftBJPairHead R R' S S' ≪≫ cyclicShiftBJDPath₁ R R' S S' ≪≫ cyclicShiftBJDPath₂ R R' S S' := by
  have hl := bjSecond_left_bridge R R' S S'
  have hr := bjSecond_right_bridge R R' S S'
  rw [bjSecond_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
