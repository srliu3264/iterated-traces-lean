import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5b0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5bhce

/-!
# Region 6f₅bh of the MIRROR mate identity — the head of the cut: block B0ᵐ (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB4, 2026-12-02 — the mirror of CS2's statement
`bkHead_eq_steps`, lower Region6f5bh, proved by G3 hand CA's diagram-level engine, `lean/.sandbox/G3/bk_head_CA/`; `REMAINING_20261202.md` §4f,
`BRIEF_6F5B_20261202.md` in `lean/.sandbox/G1/direct_plans/CS/`). Both sides are chains of landed mirror cells. The statement is FROZEN.
Until its body is proved this module is a stub for the text protocol: the proof in words is the theorem's docstring; the proving hand
replaces the body (part modules, helper lemmas and further imports of landed modules are free) and drops this sentence.

THE FRAMES (the one way in which the mirror cut differs from the letterwise image; CS2's fit answer of 2026-12-02). The cells of
`cyclicShiftMirrorSixV3` carry the g'ᵐ-block in the LANDED frame (`blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R'`,
the tail of `cyclicShiftMirrorOpenWord₅`), the steps of `cyclicShiftMirrorBHead₁` run between the letterwise words, and
`cyclicShiftMirrorBHead₁ = Frame₀ ≪≫ Step₁ ≪≫ … ≪≫ Step₁₀ ≪≫ Frame₅⁻¹` (Region6f5a0H1ᵐ). So `cyclicShiftMirrorBKWord` (Region6f5b0ᵐ) ends with the
landed block words, and `cyclicShiftMirrorBKFrame : cyclicShiftMirrorBKWord ≅ cyclicShiftMirrorBHW₇` has 24 cells: FIRST the two BLOCK CELLS —
the two cells of `cyclicShiftMirrorFrame₅` (Region6f1cᵐ), `(pentVar₂Mirror S S' R R').symm` in front of g'ᵐ's crossings and
`(pentVar₁Mirror R R' S S').symm` behind them, here with the seventeen front letters of the cut word as left context — then the letterwise
mirror of CS2's twenty-two frame cells (the first eight act on the seventeen front letters only; the last fourteen are the inverses of the
cells 19, 18, …, 6 of `cyclicShiftMirrorBCTen`, Region6f5c1aᵐ, and need the g'ᵐ words letterwise).
In this statement the frame shows twice: on the left the two block cells inside `cyclicShiftMirrorBKFrame`, on the right the first factor
`cyclicShiftMirrorFrame₀ R R' S S'` (Region6f1bᵐ: `(pentVar₂Mirror R' S S' R).symm` in front of f'ᵐ's crossings, `(pentVar₁Mirror S' R R' S).symm`
behind them — `cyclicShiftMirrorPPrimeNF` starts at the landed word `cyclicShiftMirrorOpenWord₀`, Step 1ᵐ at the letterwise
`cyclicShiftMirrorOpenWord₀Fr`). Frames among frames: no new rule.

Mirror dictionary (hand BB's `gm.py`): objects reversed, `assoc X Y Z ↔ assocInv Z Y X`, `assocNat f g h ↔ assocInvNat hᵐ gᵐ fᵐ`, `tensorIdLeft ↔
tensorIdRight`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `whiskerLeftEquiv* X ε ↔
whiskerRightEquiv* εᵐ X`, `tensorLeftIso₆₆ X e ↔ tensorRightIso₆₆ eᵐ X`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`,
`breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `syllepsis X Y ↦ syllepsis Y X`, `pentVar₂ X Y Z W ↦ pentVar₂Mirror W Z Y X`,
`cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`; generic bricks are twins at the lower argument lists.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(H)ᵐ — the head of the cut of block B0ᵐ + J1ᵐ: block B0ᵐ** (STATEMENT FROZEN; LOAN).

**Source.** CS2's statement `bkHead_eq_steps` (lower Region6f5bh; `cyclicShiftPPrimeNF ≪≫ cyclicShiftSixHead ≪≫ cyclicShiftBKFrame = Step₁ ≪≫ … ≪≫
Step₇`), read in the mirror, with the frames of the module docstring. The assembly Region6f5bᵐ uses it with (T)ᵐ (Region6f5btᵐ).

**Cells.** Left: `cyclicShiftMirrorPPrimeNF` (Region6f5aᵐ: the fourteen named cells of `cyclicShiftMirrorPPrimeCoreNF`, Region6f5a3Nᵐ, behind the
letters of the f'ᵐ-block in the landed frame and `assocInv (S' ⊗ R) R' S`); `cyclicShiftMirrorSixHead = cyclicShiftMirrorSixHeadRaw ≪⊗≫ Iso.refl _`
(Region6f5b0ᵐ, the first eleven cells of `cyclicShiftMirrorSixV3`): `cyclicShiftMirrorFPartFrame`, `slideRC1Head S R S' R'`, `cyclicShiftMirrorA2Open`,
`cyclicShiftMirrorA1Far` (the far move `(braidInterchange R' S S' R).symm`), `cyclicShiftMirrorA2Unfuse`, `cyclicShiftMirrorA4Mid`, the Yang–Baxter cell
`tensorLeftIso₆₆ S' (breenFramedIsoMirrorR R' S R)`, the counit `whiskerLeftEquivCounit S' ((assocUnit R S R').symm)`, the kill
`whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R) R')`, the unit inverted `(whiskerLeftEquivUnit S' ((assocCounit S R R').symm)).symm`;
`cyclicShiftMirrorBKFrame` (24 cells). Right: `cyclicShiftMirrorFrame₀` (two cells), then Steps 1–7 of `cyclicShiftMirrorBHead₁` (Region6f5a0H1ᵐ).

**Moves** (the lower lists, mirrored). Left: the un-kill `(whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S').symm` (the fifth
cell of the normal form; Step 1ᵐ's `cyclicShiftMirrorBPairOpen`); the block un-kill `(whiskerRightEquivCounit (syllepsis R S) (R' ⊗ S')).symm`
inside `strandRSlideAssocInvUnkillBlock S S' R' R` (BrickStrandRSlideAssocInvUnkill); `tensorLeftIso₆₆ R (breenFramedIsoMirrorR S' R' S).symm` and the
far move `(braidInterchange R S' S R').symm`, both in `strandRSlideWhiskerLeft S R' S' R`; the far move `braidInterchange S' R' R S` and
`tensorRightIso₆₆ (breenFramedIsoMirrorR S' R S).symm R'`, both in `strandRSlideWhiskerRight S R' R S'` (BrickStrandRSlideCells); then the far move,
the Yang–Baxter cell and the kill of `cyclicShiftMirrorSixHead`. Right: that un-kill, `tensorLeftIso₆₆ R (breenFramedIsoMirrorR S' R' S).symm`,
`braidInterchange S' R' R S`, `(braidInterchange R' S S' R).symm`, `tensorLeftIso₆₆ S' (breenFramedIsoMirrorR R' S R)`,
`tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R'`, `braidInterchange S S' R R'`.

**Proof (in words; the stages of the lower run of G3 hand CA, `bk_head_CA/STATUS.md` 11:41Z, with the landed MIRROR TWIN of every rule).**
(0) BOUNDARY at `v3ᵐ`. The closing `(strandRBlockOpenL S R' R S').symm` of the normal form followed by `slideRC1Head S R S' R'` is
`slideRBoundaryEAi S R' R S'` after one exchange with `cyclicShiftMirrorFPartFrame`; `slideRBoundaryEAi_eq_NF S R' R S'` (BrickSlideRBoundaryEAi, the
twin of `slideBoundaryEA_eq_NF`) replaces its thirteen cells by the seven of `slideRBoundaryEAiNF`: no closed block crossing is left.
(1) FN-U. The block un-kill and the far move `(braidInterchange R S' S R').symm` are one side of BRK-N read inverted; the lower run uses
`braid_kill_through_interchange_right_eq S R R' S'`, whose letterwise mirror is `(braid_kill_through_interchange_left_eq R S S' R').symm`
(BrickKillInterchange: the two lemmas exchange, with the sides of the equation exchanged). Its other side: the un-kill
`(whiskerRightEquivCounit (syllepsis R S) (S' ⊗ R')).symm` and the far move `braidInterchange S S' R R'` — the far move of Step 7ᵐ.
(2) KYB-U. (a) inverse pairs, zigzags, three NN; (b) SL read inverted — lower: SL-L `whiskerLeftEquivCounit_nested_eq` in TT's head form
`thetaTailHd_slotLeft R' S' S R`; mirror: SL-R `whiskerRightEquivCounit_nested_eq` (Region6fT20g; block form `whiskerRightEquivCounit_block_assocInv_eq`,
Region6f5cSLᵐ), head form `thetaTailMirrorHd_slotRight R S S' R'` (mirror Region6fT21a, G3 hand BN) — block un-kill and its four carrying cells = the
nested un-kill; (c) one triangle swap; (d) `braid_killR_through_yangBaxter_eq_tensorRight R' S R S'` (BrickKillRYangBaxterTransport, the twin of
`braid_kill_through_yangBaxter_eq_tensorLeft` at the same letters) read inverted: its four cells on the other side contain the Yang–Baxter cell
`tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R'` of Step 6ᵐ.
(3) ZIG. SL-mid puts the kill of `cyclicShiftMirrorSixHead` across the associator into the slot of the un-kill — lower: `whiskerEquivCounit_mid_eq`
(Region6fT20g), TT's head form `thetaTailHd_slotMid R' R S S'`; its mirror image is the `a•` form `whiskerEquivCounit_mid_assocInv_eq` (LA2,
BrickKillSlotMidAssocInv), for which no landed head form was found (the engine hand states one, as CA stated `bkHeadHd_nestedUnkill`); after the
inverse pairs the un-kill of the brick and this kill are a zigzag: the syllepsis triangle in that slot (`syllepsis_left_triangle_explicit`,
Weak/SyllepsisCounitForms, under `whiskerLeftEquiv_left_triangle` / `whiskerRightEquiv_left_triangle`, SlotUnitForms/Syllepsis, in the mirrored
order; packaged forms `syllepsis_zigzag_after_whiskerRight_eq_refl` / `…_whiskerLeft_eq_refl`, BrickSyllepsisZigzag).
(4) FRAMES. Three `assocNat` cells as mates (lower: `assocInvNat`), then exchanges, inverse pairs, associator zigzags, triangle swaps. In the
mirror the two block cells of `cyclicShiftMirrorBKFrame` (g'ᵐ-block) and the two cells of `cyclicShiftMirrorFrame₀` (f'ᵐ-block) are four more
frame cells: they meet the frame cells of the mirrored twenty-two and of Steps 1ᵐ–7ᵐ on the same letters — pentagon variations among
pentagon variations, no new rule.
The lower run: 284 primitive cells to the empty chain; 5699 moves = 5540 exchanges, 97 inverse pairs, 44 associator zigzags, 6 triangle
swaps, 3 NN, 3 mates, 3 bricks, 2 slot rules, 1 syllepsis zigzag (with lazy opening: 3127 exchanges in 270 runs). -/
theorem bkHeadMirror_eq_steps (R R' S S' : B) :
    cyclicShiftMirrorPPrimeNF R R' S S' ≪≫ cyclicShiftMirrorSixHead R R' S S' ≪≫ cyclicShiftMirrorBKFrame R R' S S' =
      cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁ R R' S S' ≪≫ cyclicShiftMirrorBHStep₂ R R' S S' ≪≫
        cyclicShiftMirrorBHStep₃ R R' S S' ≪≫ cyclicShiftMirrorBHStep₄ R R' S S' ≪≫ cyclicShiftMirrorBHStep₅ R R' S S' ≪≫
        cyclicShiftMirrorBHStep₆ R R' S S' ≪≫ cyclicShiftMirrorBHStep₇ R R' S S' := by
  have hl := bkHeadMirror_left_bridge R R' S S'
  have hr := bkHeadMirror_right_bridge R R' S S'
  rw [bkHeadMirror_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
