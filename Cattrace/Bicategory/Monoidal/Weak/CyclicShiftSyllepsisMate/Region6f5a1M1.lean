import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideA
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAi

/-!
# Region 6f₅a₁: the four-slide block of the P′-side in strand form — moves 1–3 of 6

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`,
Stage 3, HEAD block; G1 hand RB, 2026-12-02, with SU2's move engine; plan: the four strand identities instead of a flat chain with
boundary bricks, CS2's and the lead's word of 2026-12-02). `cyclicShiftSlideWHexMid R R' S S'` slides the strand `S` across `S ⊗ a_{S',R',R}` and the three letters of `S ⊗ hexSTgt R' R S'`, the block
crossing of `S` closed before and after each slide. By the four slide identities (`strandSlideAssoc_eq`, `strandSlideWhiskerRight_eq`,
`strandSlideAssocInv_eq`, `strandSlideWhiskerLeft_eq`: BrickStrandSlideA, R, Ai, L) each letter slide is its strand cell between the opening
of the block before it and the closing after it; the closing after one slide and the opening before the next are the same cell inverted and
cancel, so the block is the opening `strandBlockOpenR S S' R' R`, the four strand cells in the cyclic order A, R, A′, L with the two
unfusions after the first, and the closing `(strandBlockOpenR S R' R S')⁻¹`.
This module: the hom-level chain from the strand form with every strand cell replaced by the right side of its identity (sixteen
cells) to the six cells of `cyclicShiftSlideWHexMid`: five cancellations of an opening against its inverse, two of them after an
exchange with the unfusions (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `bA`, `bR`, `bAi`, `bL` are the four letter slides `braidNat (𝟙 S) ℓ` of `cyclicShiftSlideWHexMid`
(`ℓ = a_{S',R',R}`, `b_{R',S'} ⊗ R`, `a•_{R',S',R}`, `R' ⊗ b_{R,S'}`), `c2`, `c3` its two unfusions `tensorLeftComp⁻¹` of `S ⊗ hexSTgt R' R S'`;
`oR1`, `oL1`, `oLb`, `oRc`, `oRd` are the openings `strandBlockOpenR S S' R' R`, `strandBlockOpenL S S' R' R`, `strandBlockOpenL S R' S' R`,
`strandBlockOpenR S R' S' R`, `strandBlockOpenR S R' R S'` of the block crossing before the first slide and after each slide; `⁻¹` marks the
inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Moves 1–3 of the boundary between the strand form and the letter slides: `oR1` and `oR1⁻¹` cancel; `oL1` and `c2 c3` are exchanged; `oL1` and `oL1⁻¹` cancel. -/
theorem slideWHexMid_strand_moves₁ (R R' S S' : B) :
    𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ◁ ((strandBlockOpenR S S' R' R).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ◁ ((strandBlockOpenR S S' R' R).inv) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((strandBlockOpenL S S' R' R).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ◁ ((strandBlockOpenL S S' R' R).inv ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).inv ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).inv ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').hom ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').inv ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) =
    𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ (braid S ((S' ⊗ R') ⊗ R) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ (braid S ((S' ⊗ R') ⊗ R) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).inv ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).inv ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').hom ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').inv ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) := by
  calc _ = 𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ◁ (((strandBlockOpenR S S' R' R).hom ≫ (strandBlockOpenR S S' R' R).inv)) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((strandBlockOpenL S S' R' R).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ◁ ((strandBlockOpenL S S' R' R).inv ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).inv ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).inv ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').hom ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').inv ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) := by bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        (_ ◁ (strandBlockOpenL S S' R' R).hom ≫ (𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S')) ⊗≫
            (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ⊗≫
            ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv) ⊗≫
            𝟙 ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ▷ _) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ◁ ((strandBlockOpenL S S' R' R).inv ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).inv ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).inv ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').hom ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').inv ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ (braid S ((S' ⊗ R') ⊗ R) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ (braid S ((S' ⊗ R') ⊗ R) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ◁ (((strandBlockOpenL S S' R' R).hom ≫ (strandBlockOpenL S S' R' R).inv) ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).inv ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).inv ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').hom ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').inv ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
