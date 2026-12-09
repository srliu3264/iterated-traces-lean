import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5b0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5btdf
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5btdv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5btdw
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5btdz

/-!
# Region 6f₅bt of the MIRROR mate identity — the tail of the cut: Sixᵐ behind its first kill against Steps 8, 9, 10 (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB4, 2026-12-02 — the mirror of CS2's statement
`bkSixTail_eq_frame_steps`, lower Region6f5bt, proved by G3 hand RC as a pure frame junction in Region6f5bta–bti; `REMAINING_20261202.md` §4f,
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
In this statement the frame shows twice: inside `cyclicShiftMirrorBKFrame` (its two block cells) and as the last factor
`(cyclicShiftMirrorFrame₅ R R' S S').symm` of the right side (`cyclicShiftMirrorSixTail` ends at the landed word `cyclicShiftMirrorOpenWord₅`,
Step 10ᵐ at the letterwise `cyclicShiftMirrorOpenWord₅Fr`).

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

/-- **(T)ᵐ — the tail of the cut of block B0ᵐ + J1ᵐ: a pure frame junction** (STATEMENT FROZEN; LOAN).

**Source.** CS2's statement `bkSixTail_eq_frame_steps` (lower Region6f5bt; `cyclicShiftSixTail = cyclicShiftBKFrame ≪≫ Step₈ ≪≫ Step₉ ≪≫ Step₁₀`),
read in the mirror, with the frames of the module docstring. The assembly Region6f5bᵐ uses it with (H)ᵐ (Region6f5bhᵐ).

**Cells.** Left, `cyclicShiftMirrorSixTail = Iso.refl _ ≪⊗≫ cyclicShiftMirrorSixTailRaw` (Region6f5b0ᵐ), fifteen named cells, every one with the
g'ᵐ-block in the landed frame in its right context: `cyclicShiftMirrorA6Pre`, `cyclicShiftMirrorA4Post`, `cyclicShiftMirrorA5Pre` (frames; Region6f4c5Dᵐ,
c3Dᵐ, c4Dᵐ), the Yang–Baxter cell `tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R`, the counit `whiskerRightEquivCounit ((assocUnit S' S R').symm) R`,
`cyclicShiftMirrorA6Mid`, the far move `braidInterchange S R' S' R`, the kill `whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')`,
`cyclicShiftMirrorA6Post`, `cyclicShiftMirrorA5Post`, and the last five cells of `Λ_Rᵐ`: `(assocUnit R' S (S' ⊗ R)).symm`,
`(assocCounit (R' ⊗ S) S' R).symm`, `strandBlockHexToHalfLeft R' S S' R`, `whiskerLeftEquivCounit S ((assocUnit R' S' R).symm)`,
`whiskerLeftEquivCounit S (assocCounit S' R R')`. Right: `cyclicShiftMirrorBKFrame` (24 cells: the two block cells, then the twenty-two),
`cyclicShiftMirrorBHStep₈` (eight frame cells, then the same Yang–Baxter cell), `cyclicShiftMirrorBHStep₉` (five frame cells, the same far move),
`cyclicShiftMirrorBHStep₁₀` (the associator passes `S'×S`, the same kill, then the nineteen cells of `cyclicShiftMirrorBCTen`) — Region6f5a0H1ᵐ, with
their cores `cyclicShiftMirrorBCEight`, `cyclicShiftMirrorBCNine`, `cyclicShiftMirrorBCKill`, `cyclicShiftMirrorBCTen` (`bhStepMirror₈/₉/₁₀_eq_core`,
Region6f5c1cᵐ–eᵐ) — and `(cyclicShiftMirrorFrame₅ R R' S S').symm` (the two block cells inverted, with the `Pᵐ`-part of `Word₅ᵐ` as left context).

**Proof (in words; the mirror of the lower one, plus the block cells).** The three moves — the Yang–Baxter cell, the far move, the kill — are
the same cells on both sides, in the same order. (1) The last fourteen cells of `cyclicShiftMirrorBKFrame` are the inverses of the cells 19, …, 6
of `cyclicShiftMirrorBCTen` and act on the letters of the g'ᵐ-block (in the mirrored frame), which Steps 8ᵐ, 9ᵐ and the kill do not touch:
exchange them to the end and cancel fourteen inverse pairs. (2) The two block cells act on the block words only; no cell of
`cyclicShiftMirrorSixTail`, none of Steps 8ᵐ, 9ᵐ, the kill or the cells 1–5 of `cyclicShiftMirrorBCTen` touches the block words: after (1) the two
block cells travel to the end by bare exchanges and meet `(cyclicShiftMirrorFrame₅).symm` as one inverse pair each. (3) What is left compares
the frames of `S×S' · R'×S' · R'×S · R'×R` and of the kill on the two sides: on the right the frames of Steps 8ᵐ, 9ᵐ, 10ᵐ in the words of
Region6f5a0H1ᵐ (the cores above, the first five cells of `cyclicShiftMirrorBCTen`), on the left the net frames `cyclicShiftMirrorA6Pre … A5Post` and
the closing cells of `Λ_Rᵐ` — inverse pairs, zigzags of `a ⊣ a•`, triangle swaps, pentagon variations as mates; no brick, no slot rule.
The lower run (G3 hand RC, chain engine with reducer): 156 cells to the empty chain in 1566 moves, no rule beyond the frame reductions;
the same engine on this statement has 2 + 2 more cells (the block cells and their inverses). -/
theorem bkSixTailMirror_eq_frame_steps (R R' S S' : B) :
    cyclicShiftMirrorSixTail R R' S S' =
      cyclicShiftMirrorBKFrame R R' S S' ≪≫ cyclicShiftMirrorBHStep₈ R R' S S' ≪≫ cyclicShiftMirrorBHStep₉ R R' S S' ≪≫
        cyclicShiftMirrorBHStep₁₀ R R' S S' ≪≫ (cyclicShiftMirrorFrame₅ R R' S S').symm := by
  have hl := bkTailMirror_sixTail_bridge R R' S S'
  have hr := bkTailMirror_right_bridge R R' S S'
  rw [← bkTailMirror_left_top R R' S S', bkTailMirror_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
