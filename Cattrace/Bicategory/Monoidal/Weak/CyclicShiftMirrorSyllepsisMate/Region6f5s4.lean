import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s4g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s4q
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s4r

/-!
# Region 6f5s4 of the MIRROR mate identity — the second half — Y1ᵐ to the end, the double kill, the first two moves of `Reduceᵐ₀` to the front (surgery of block B1ᵐ, step s4ᵐ) (STATEMENT STUB)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement: G1 hand BB3, 2026-12-02 — the letterwise mirror of
CS's statement `bjSecond_eq_pair_reduce` (lower Region6f5s4, md5 f9a95436; proof: G3's engine, Region6f5s4a–q)).
Both sides are chains of landed mirror cells, each the letterwise image of the lower cell of the same name (Region6f5s0ᵐ, Region6f5j0ᵐ,
Region6f5jc0ᵐ, Region6f5jd0ᵐ, Region6f5a0H1ᵐ). The statement is FROZEN.

Mirror dictionary (hand BB's `gm.py`; every cell of the chains is the letterwise image of the lower cell in the same place): objects reversed,
`assoc X Y Z ↔ assocInv Z Y X`, `assocNat f g h ↔ assocInvNat hᵐ gᵐ fᵐ`, `tensorIdLeft ↔ tensorIdRight`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`,
`assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `tensorLeftIso₆₆ X e ↔ tensorRightIso₆₆ eᵐ X`,
`braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `syllepsis X Y ↦ syllepsis Y X`;
the slide cells `strandSlideWhiskerRight/Left ↦ strandRSlideWhiskerLeft/Right`, `strandSlideAssocInv/Assoc ↦ strandRSlideAssoc/AssocInv`
(BrickStrandRSlideCells) at the lower argument lists, `strandSlideNWinLeft/Right ↦ strandRSlideNWinRight/Left` (BrickStrandRSlideKillCells);
bricks: `strandSlideNWin_left_eq_right ↦ strandRSlideNWin_right_eq_left` (BrickStrandRSlideKillWindow), `braid_double_kill_through_yangBaxter_eq_tensorRight ↦
braid_double_killR_through_yangBaxter_eq_tensorLeft` (BrickDoubleKillRYangBaxterTransport), `triangleSlideRouteFirst ↦ triangleSlideRRouteFirst`
(BrickTetrahedronRWordG), both at the lower argument lists; the interchange lemmas on abstract letters of the lower part modules are bare-bicategory
statements and serve the mirror as they are, with left and right contexts exchanged.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The second half — Y1ᵐ to the end, the double kill, the first two moves of `Reduceᵐ₀` to the front (surgery of block B1ᵐ, step s4ᵐ)** (STATEMENT FROZEN; LOAN).

**Source.** CS's statement `bjSecond_eq_pair_reduce` (lower Region6f5s4, md5 f9a95436; proof: G3's engine, Region6f5s4a–q); this is its letterwise mirror (module docstring).

**Proof (in words; the mirror of CS's).** Cells on the left: Step 1 = the pair opened (`cyclicShiftMirrorBPairOpen` in the context of the
frame word) and four frame cells on the pair; Step 2 = `Y1ᵐ` (a Yang–Baxter cell `breenFramedIsoMirrorR … .symm` under its six-letter tensorator);
`cyclicShiftMirrorBJCFrameCore` in its context (six frame cells; `cyclicShiftMirrorFrameA`, a Yang–Baxter cell, an associator passing a crossing);
`cyclicShiftMirrorBJLastTail` (three slides, `θ′ᵐ`); `cyclicShiftMirrorBJKills` (ten cells). (1) `Y1ᵐ` acts on six letters disjoint from the
letters of the core and of the three slides: move it past the three slides (interchange), next to `θ′ᵐ`. (2) `Y1ᵐ`, `θ′ᵐ` and the first four
cells of `cyclicShiftMirrorBJKills` are the LEFT side of BRK-KK₂ᵐ transported, `braid_double_killR_through_yangBaxter_eq_tensorLeft`
(BrickDoubleKillRYangBaxterTransport) at the letters of the lower proof's `braid_double_kill_through_yangBaxter_eq_tensorRight S' S R' R`, in
context (coherence); rewrite to its RIGHT side: a kill, the unit pair of an associator removed, a nested kill, a counit. (3) The first of these
kills acts on two letters untouched by the three slides: move it across them (interchange); with the last two cells of the core it is
`cyclicShiftMirrorReduce₀Step1`, `Step2` in the context of the pair. (4) These four cells act on letters disjoint from the pair's four frame
cells and from the six frame cells of the core: move them to the front (interchanges) — the left side is now `cyclicShiftMirrorBJPairHead`,
then the pair's frame, the six frame cells and two slide cells (= `cyclicShiftMirrorBJDPath₁`), then a slide cell, the unit pair, the kill, the
counit and the last six cells of `cyclicShiftMirrorBJKills` (= `cyclicShiftMirrorBJDPath₂`); coherence. Four interchanges, each stated once on
abstract letters, one coherence proof between two of them. The lower proof is G3's engine run on CS's statement; the same engine run on this
statement, with the dictionary of the module docstring for the bricks, gives the mirror proof. -/
theorem bjSecondMirror_eq_pair_reduce (R R' S S' : B) :
    cyclicShiftMirrorBHStep₁ R R' S S' ≪≫ cyclicShiftMirrorBHStep₂ R R' S S' ≪≫ cyclicShiftMirrorBJCFrame R R' S S' ≪≫
        cyclicShiftMirrorBJLastTail R R' S S' ≪≫ cyclicShiftMirrorBJKills R R' S S' =
      cyclicShiftMirrorBJPairHead R R' S S' ≪≫ cyclicShiftMirrorBJDPath₁ R R' S S' ≪≫ cyclicShiftMirrorBJDPath₂ R R' S S' := by
  have hl := bjSecondMirror_left_bridge R R' S S'
  have hr := bjSecondMirror_right_bridge R R' S S'
  rw [bjSecondMirror_chain_eq R R' S S'] at hl
  exact hl.trans hr.symm

end BraidedMonoidalBicategory
end Cattrace
