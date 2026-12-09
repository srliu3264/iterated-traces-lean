import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideSndv

/-!
# A crossing letter passes a two-strand block in the SECOND slot of the braiding, on the fully opened block word (N-c of (u6))

Generic brick (G1 hand UA, 2026-12-02; sub-node N-c of `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`, region N of (u6):
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 4, `P0.md` §2, §5). For 0-cells `X, Y, Z, W` the pseudonaturality cell of the
braiding at the 1-cell `(U_{X⊗Y}, b_{Z,W})`,

  `braidNat (𝟙 (X ⊗ Y)) (braid Z W) : (U_{X⊗Y} ⊗ b_{Z,W}) ⊙ b_{X⊗Y,W⊗Z} ≅ b_{X⊗Y,Z⊗W} ⊙ (b_{Z,W} ⊗ U_{X⊗Y})`,

read between the two LEFT-BLOCK-FIRST openings of the two block braidings (`blockBraidOpenL X Y Z W`, `blockBraidOpenL X Y W Z` in their
frames `blockBraidFramedIso`, lower Region5a) is an explicit chain of seventeen landed cells on the opened words: the letter `b_{Z,W}`
passes the strand `X` and then the strand `Y`, each time by the Yang–Baxter cell of the MIRROR kit's family,
`(breenFramedIsoMirrorR X Z W)⁻¹` under `− ⊗ Y` and `(breenFramedIsoMirrorR Y Z W)⁻¹` under `X ⊗ −` (`tensorRightIso₆₆`, `tensorLeftIso₆₆`),
between frame cells (naturality squares of `a`, `a•` at the letter, unit constraints, units and counits of `a`, `pentVar₄`, `pentRev`).

* `blockBraidSlideSndPath X Y Z W` — the chain (generated: `lean/.sandbox/G1/direct_plans/U6/gen/gen_slide.py`);
* `blockBraidSlideSndOpen X Y Z W` — the inverse pseudonaturality cell between the two opened block braidings;
* `blockBraidSlideSndOpen_eq_path` — the two agree (statement; one `sorry`).

In the crossing-word model (strands `X, Y, Z, W`; the L-word is `Y×Z · Y×W · X×Z · X×W`) the path is `YB(X;Z,W)`, `YB(Y;Z,W)`.
`breenFramedIsoMirrorR P Q R` is by definition the second-slot slide `braidNat (𝟙 P) (braid Q R)` between the two variations
`hexRVarFirst`, `hexRVarLast` of the hexagon `R` (mirror Region6f1a), so neither Breen's axiom nor the syllepsis is used. The binder is
`[SyllepticMonoidalBicategoryWeak B]` only because the frame abbreviations `blockBraidFront`, `blockBraidBack`, `blockBraidFramedIso` of
Region5a carry it. Use: `N1⁻¹` of (u6) at `(S', R, R', S)` (the cells are then r1ᵐ, r3ᵐ of `cyclicShiftMirrorReduce₀ S S' R R'`), `N2` at
`(R, R', S', S)` inverted.

Edge cases checked: the statement is an equation of parallel 2-isomorphisms (both definitions typecheck with the same type); `Z = W`
and `X = Y` are instances with no degeneration (the two words stay different); at `X` or `Y` the unit object nothing collapses (the
fully weak class has no unit normalization). Truth: by the proof below; the two sides have the same two hexagon-modification squares
and differ by constraint cells of the monoidal bicategory only. Search (2026-12-02): `grep -rn "braidNat (𝟙 (" lean/Cattrace` gives no
lemma opening a block slide on `blockBraidWordL`; the names: 0 hits.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The letter `b_{Z,W}` passes the block `X ⊗ Y` on the opened word: from `blockBraidFront ⊙ blockBraidWordL X Y Z W ⊙ blockBraidBack`
followed by `b_{Z,W} ⊗ U_{X⊗Y}` to `U_{X⊗Y} ⊗ b_{Z,W}` followed by the same word at `X Y W Z`. Seventeen cells: c1–c2 the letter enters the
back frame (`tensorIdRight`, `assocNat`); c3–c4 a unit pair of `a`; c5 the Yang–Baxter cell `(breenFramedIsoMirrorR X Z W)⁻¹` under
`− ⊗ Y`; c6 the frame `pentVar₄ X Z W Y` with a counit pair; c7 `assocInvNat` at the letter; c8 a unit pair; c9 the Yang–Baxter cell
`(breenFramedIsoMirrorR Y Z W)⁻¹` under `X ⊗ −`; c10–c11 two counits of the front frame; c12–c13 the letter leaves the front frame
(`assocNat`, `tensorIdLeft`); c14–c16 the frame of the new word (`assocCounit⁻¹`, `pentRev X W Z Y`, `assocUnit`). -/
def blockBraidSlideSndPath (X Y Z W : B) :
    (blockBraidFront X Y Z W ≫ blockBraidWordL X Y Z W ≫ blockBraidBack X Y Z W) ≫ (braid Z W ⊗ₘ 𝟙 (X ⊗ Y)) ≅
      (𝟙 (X ⊗ Y) ⊗ₘ braid Z W) ≫ (blockBraidFront X Y W Z ≫ blockBraidWordL X Y W Z ≫ blockBraidBack X Y W Z) :=
  Iso.refl _ ≪⊗≫
    -- c1: the unit constraint of the passive block
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y ≫ assocInv Z (W ⊗ X) Y ≫ (assocInv Z W X ⊗ₘ 𝟙 Y) ≫ assoc (Z ⊗ W) X Y) ((tensorIdRight (braid Z W) X Y).symm) ≪⊗≫
    -- c2: the letter enters the back frame
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y ≫ assocInv Z (W ⊗ X) Y ≫ (assocInv Z W X ⊗ₘ 𝟙 Y)) ((assocNat (braid Z W) (𝟙 X) (𝟙 Y)).symm) ≪⊗≫
    -- c3
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y)) (whiskerRightIso ((assocUnit Z (W ⊗ X) Y).symm) ((assocInv Z W X ⊗ₘ 𝟙 Y) ≫ ((braid Z W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c4
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ (assocInv Z W X ⊗ₘ 𝟙 Y) ≫ ((braid Z W ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit W Z X) Y) (assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c5: the letter passes the strand `X` (Yang–Baxter under `− ⊗ Y`)
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y) (whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirrorR X Z W) Y).symm) ((assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c6a
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) (whiskerRightIso ((whiskerLeftEquivCounit X (assocCounit Z W Y)).symm) (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ (assoc X Z W ⊗ₘ 𝟙 Y) ≫ ((𝟙 X ⊗ₘ braid Z W) ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c6b: the frame between the two strands
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) (whiskerRightIso (pentVar₄ X Z W Y) (((𝟙 X ⊗ₘ braid Z W) ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c7: the letter passes the middle associator
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) (whiskerRightIso ((assocInvNat (𝟙 X) (braid Z W) (𝟙 Y)).symm) ((assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c8
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y))) (whiskerRightIso (whiskerLeftEquivUnit X (assocUnit W Z Y)) (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c9: the letter passes the strand `Y` (Yang–Baxter under `X ⊗ −`)
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ assoc X (Y ⊗ Z) W) (whiskerRightIso ((tensorLeftIso₆₆ X (breenFramedIsoMirrorR Y Z W)).symm) ((𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c10
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) (whiskerRightIso (assocCounit X (Y ⊗ Z) W) ((𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c11
    whiskerLeftIso (assoc X Y (Z ⊗ W)) (whiskerRightIso (whiskerLeftEquivCounit X (assocCounit Y Z W)) ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c12: the letter leaves the front frame
    whiskerRightIso ((assocNat (𝟙 X) (𝟙 Y) (braid Z W)).symm) ((𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y) ≪⊗≫
    -- c13
    whiskerRightIso (tensorIdLeft X Y (braid Z W)) (assoc X Y (W ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y) ≪⊗≫
    -- c14
    whiskerLeftIso ((𝟙 (X ⊗ Y) ⊗ₘ braid Z W) ≫ assoc X Y (W ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) (whiskerRightIso ((assocCounit X (Y ⊗ W) Z).symm) ((𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c15
    whiskerLeftIso ((𝟙 (X ⊗ Y) ⊗ₘ braid Z W) ≫ assoc X Y (W ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) (whiskerRightIso (pentRev X W Z Y) (((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
    -- c16
    whiskerLeftIso ((𝟙 (X ⊗ Y) ⊗ₘ braid Z W) ≫ assoc X Y (W ⊗ Z) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫ assoc X (Y ⊗ W) Z ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ assocInv X W (Z ⊗ Y) ≫ assocInv (X ⊗ W) Z Y ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y)) (whiskerRightIso (assocUnit W (Z ⊗ X) Y) ((assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y)) ≪⊗≫
  Iso.refl _

/-- `(braidNat (𝟙 (X ⊗ Y)) (braid Z W))⁻¹` between the opened block braidings: `b_{X⊗Y,Z⊗W}` closed from its left-block-first opening
(`blockBraidFramedIso X Y Z W`, `blockBraidOpenL X Y Z W`), the pseudonaturality cell inverted, `b_{X⊗Y,W⊗Z}` opened left-block-first. -/
def blockBraidSlideSndOpen (X Y Z W : B) :
    (blockBraidFront X Y Z W ≫ blockBraidWordL X Y Z W ≫ blockBraidBack X Y Z W) ≫ (braid Z W ⊗ₘ 𝟙 (X ⊗ Y)) ≅
      (𝟙 (X ⊗ Y) ⊗ₘ braid Z W) ≫ (blockBraidFront X Y W Z ≫ blockBraidWordL X Y W Z ≫ blockBraidBack X Y W Z) :=
  whiskerRightIso
      (blockBraidFramedIso X Y Z W ≪≫
        whiskerLeftIso (blockBraidFront X Y Z W)
          (whiskerRightIso (blockBraidOpenL X Y Z W) (blockBraidBack X Y Z W))).symm
      (braid Z W ⊗ₘ 𝟙 (X ⊗ Y)) ≪≫
    (braidNat (𝟙 (X ⊗ Y)) (braid Z W)).symm ≪≫
    whiskerLeftIso (𝟙 (X ⊗ Y) ⊗ₘ braid Z W)
      (blockBraidFramedIso X Y W Z ≪≫
        whiskerLeftIso (blockBraidFront X Y W Z)
          (whiskerRightIso (blockBraidOpenL X Y W Z) (blockBraidBack X Y W Z)))

/-- **N-c.** The pseudonaturality cell of the braiding at `(U_{X⊗Y}, b_{Z,W})` between the left-block-first openings is the explicit chain
`blockBraidSlideSndPath X Y Z W`.

**Source.** The agents' statement (region N of (u6), G1). Its content is Stay's modification axiom of the hexagon `S`
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1122–1180; the class field `hexagonS_naturality`) at `(U_X, U_Y, b_{Z,W})`.

**Proof (complete, in words).** (1) Unit constraint. By `braidNat_natural` at the 2-cell `(ι_{X,Y}, 𝟙)` (`ι = (tensorFun B).mapId (X, Y)`),
`braidNat (𝟙 (X ⊗ Y)) (braid Z W)` is `braidNat (𝟙 X ⊗ₘ 𝟙 Y) (braid Z W)` between `tensorIdLeft X Y (braid Z W)` and
`tensorIdRight (braid Z W) X Y`: the cells c13 and c1 of the path. (2) Frames. `blockBraidFramedIso X Y Z W` inserts three unit/counit
pairs of `a` on each side of `b_{X⊗Y,Z⊗W}`, and `blockBraidOpenL = blockBraidFramedToHalfL ≪≫ blockBraidHalfLToWordL` opens
`a•_{X,Y,Z⊗W} ⊙ b_{X⊗Y,Z⊗W} ⊙ a•_{Z⊗W,X,Y}` by `hexS X Y (Z ⊗ W)`; likewise at `(X, Y, W, Z)`. (3) The hexagon's modification axiom,
`braidNat_block_passes_snd_eq_strands X Y (braid Z W)` (BrickSlideBlockSnd): between `hexS X Y (W ⊗ Z)` and `(hexS X Y (Z ⊗ W))⁻¹`, which
cancel the two `hexS` of step (2), the slide is `whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) (braid Z W))` and
`whiskerNatRight (braidNat (𝟙 X) (braid Z W)) (𝟙 Y)` with the three `a•`-squares at the letter (c2, c7, c12 after the frames are moved:
`assocNat`/`assocInvNat` squares of the same letter are mates, `assocUnit_isModif`, `assocCounit_isModif`). (4) Each strand slide is the
kit's Yang–Baxter cell by definition: `breenFramedIsoMirrorR P Z W = (hexRVarFirst P W Z)⁻¹ ; a ◁ braidNat (𝟙 P) (braid Z W) ▷ a ;
hexRVarLast P Z W` (mirror Region6f1a) for `P = Y`, `X`; transported along `X ⊗ −`, `− ⊗ Y` by the pseudofunctor `⊗`
(`whiskerNatLeft_id_eq_tlWhisk`, `tlWhisk_trans`, `tlWhisk_eq_tensorLeftIso₆₆` and the right twins, as in BrickYangBaxterTransport) the two
strand slides are `tensorLeftIso₆₆ X (breenFramedIsoMirrorR Y Z W)` and `tensorRightIso₆₆ (breenFramedIsoMirrorR X Z W) Y` between the
transported variations: c9 and c5. (5) The transported variations are `tensorLeftIso₃₃ X (hexR Y · ·)` and `tensorRightIso₃₃ (hexR X · ·) Y`
with one unit or counit of `a` inserted (`varSrcFirst`, `varSrcLast` unfolded); they cancel the same cells of
`blockBraidHalfLToWordL X Y Z W` (closing) and `blockBraidHalfLToWordL X Y W Z` (opening). (6) What is left are constraint cells: the
unit/counit pairs of step (2) and of the variations, which cancel by the triangle identities of `a ⊣ a•` and their transports
(`assocUnit_assocCounit_left/right`, `whiskerLeftEquiv_…`, `whiskerRightEquiv_…`, AssocEquivTriangles) down to c3, c4, c6a, c8, c10, c11,
c14, c16; and `pentVar₄ X Z W Y` of the closing (c6b) against `(pentVar₄ X W Z Y)⁻¹` of the opening, which after its own unit and counit
are cancelled is `pentRev X W Z Y` (c15; both are mates of the pentagonator, `fullMate` unfolded). In the form of Region6fT21 (chains in
Cayley normal form over `HeadAction`): bridge lemmas for `blockBraidFramedIso`, `blockBraidOpenL`, `breenFramedIsoMirrorR`, the pentagon
mates, with step (3) as the one rule; then exchanges, inverse pairs and zigzags only. -/
theorem blockBraidSlideSndOpen_eq_path (X Y Z W : B) :
    blockBraidSlideSndOpen X Y Z W = blockBraidSlideSndPath X Y Z W := by
  have hO : blockBraidSlideSndOpen X Y Z W = blockBraidSlideSndOpenTop X Y Z W := blockBraidSlideSndT_open_top X Y Z W
  have hP : blockBraidSlideSndPath X Y Z W = blockBraidSlideSndPathC X Y Z W := rfl
  have hl := blockBraidSlideSndT_path_bridge X Y Z W
  have hr := blockBraidSlideSndT_route_bridge X Y Z W
  rw [blockBraidSlideSndT_chain_eq X Y Z W] at hl
  rw [hO, hP]
  exact hl.trans hr.symm

end BraidedMonoidalBicategory

end Cattrace
