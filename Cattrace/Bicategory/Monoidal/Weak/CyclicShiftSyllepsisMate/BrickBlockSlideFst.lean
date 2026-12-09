import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBlockSlideFstaf

/-!
# A crossing letter passes a two-strand block in the FIRST slot of the braiding, on the fully opened block word (N-d of (u6))

Generic brick (G1 hand UA, 2026-12-02; sub-node N-d of `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`, region N of (u6):
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 4, `P0.md` §2, §5). The twin of BrickBlockSlideSnd. For 0-cells `X, Y, Z, W`
the pseudonaturality cell of the braiding at the 1-cell `(b_{X,Y}, U_{Z⊗W})`,

  `braidNat (braid X Y) (𝟙 (Z ⊗ W)) : (b_{X,Y} ⊗ U_{Z⊗W}) ⊙ b_{Y⊗X,Z⊗W} ≅ b_{X⊗Y,Z⊗W} ⊙ (U_{Z⊗W} ⊗ b_{X,Y})`,

read between the two RIGHT-BLOCK-FIRST openings of the two block braidings (`blockBraidOpenR X Y Z W`, `blockBraidOpenR Y X Z W` in their
frames `blockBraidFramedIso`, lower Region5a) is an explicit chain of eighteen landed cells on the opened words: the letter `b_{X,Y}`
passes the strand `W` and then the strand `Z`, each time by the Yang–Baxter cell of the LOWER kit's family,
`(breenFramedIsoMirror X Y W)⁻¹` under `Z ⊗ −` and `(breenFramedIsoMirror X Y Z)⁻¹` under `− ⊗ W` (`tensorLeftIso₆₆`, `tensorRightIso₆₆`),
between frame cells (naturality squares of `a`, `a•` at the letter, unit constraints, units and counits of `a`, `pentVar₁Mirror`,
`pentagonator`, `pentRev`, `pentVar₂`).

* `blockBraidSlideFstPath X Y Z W` — the chain (generated: `lean/.sandbox/G1/direct_plans/U6/gen/gen_slide.py`);
* `blockBraidSlideFstOpen X Y Z W` — the inverse pseudonaturality cell between the two opened block braidings;
* `blockBraidSlideFstOpen_eq_path` — the two agree (statement; one `sorry`).

In the crossing-word model (the R-word is `Y×Z · X×Z · Y×W · X×W`) the path is `YBi(X;Y,W)`, `YBi(X;Y,Z)`.
`breenFramedIsoMirror X Y V` is by definition the first-slot slide `braidNat (braid X Y) (𝟙 V)` between the two variations
`hexSVarFirst`, `hexSVarLast` of the hexagon `S` (`Weak/SyllepsisYangBaxterMirror`), so neither Breen's axiom nor the syllepsis is used;
the binder `[SyllepticMonoidalBicategoryWeak B]` is that of Region5a's frame abbreviations. Use: `N1⁻¹` of (u6) at `(S', R, S, R')` (the
cells are then those of the two kill bricks of the head half and of r1, r3 of `cyclicShiftReduce₀ R R' S S'`), `N2` at `(R', R, S', S)`
inverted.

Edge cases checked: the statement is an equation of parallel 2-isomorphisms (both definitions typecheck with the same type); `X = Y`
and `Z = W` are instances with no degeneration; at `Z` or `W` the unit object nothing collapses. Truth: by the proof below; the two
sides have the same two hexagon-modification squares and differ by constraint cells only. Search (2026-12-02): no landed lemma opens a
block slide on `blockBraidWordR`; the names: 0 hits.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The letter `b_{X,Y}` passes the block `Z ⊗ W` on the opened word: from `blockBraidFront ⊙ blockBraidWordR X Y Z W ⊙ blockBraidBack`
followed by `U_{Z⊗W} ⊗ b_{X,Y}` to `b_{X,Y} ⊗ U_{Z⊗W}` followed by the same word at `Y X Z W`. Eighteen cells: d0 the back frame
(`(pentVar₁Mirror Z W X Y)⁻¹`); d1–d2 the letter enters it (`tensorIdLeft`, `assocInvNat`); d3 a counit pair of `a`; d4 the Yang–Baxter cell
`(breenFramedIsoMirror X Y W)⁻¹` under `Z ⊗ −`; d5–d6 the frame `(pentagonator Z X Y W)⁻¹` with a unit; d7 `assocNat` at the letter; d8 a
counit pair; d9 the Yang–Baxter cell `(breenFramedIsoMirror X Y Z)⁻¹` under `− ⊗ W`; d10–d11 the front frame (`pentRev X Y Z W`, a unit);
d12–d13 the letter leaves it (`assocInvNat`, `tensorIdRight`); d14–d16 the frame of the new word (`assocUnit`, `(pentVar₂ Y X Z W)⁻¹`,
`pentagonator Z Y X W`, `pentVar₁Mirror Z W Y X`). -/
def blockBraidSlideFstPath (X Y Z W : B) :
    (blockBraidFront X Y Z W ≫ blockBraidWordR X Y Z W ≫ blockBraidBack X Y Z W) ≫ (𝟙 (Z ⊗ W) ⊗ₘ braid X Y) ≅
      (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ (blockBraidFront Y X Z W ≫ blockBraidWordR Y X Z W ≫ blockBraidBack Y X Z W) :=
  Iso.refl _ ≪⊗≫
    -- d0: the back frame
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) (whiskerRightIso ((pentVar₁Mirror Z W X Y).symm) ((𝟙 (Z ⊗ W) ⊗ₘ braid X Y))) ≪⊗≫
    -- d1: the unit constraint of the passive block
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc W X Y) ≫ assocInv Z W (X ⊗ Y)) ((tensorIdLeft Z W (braid X Y)).symm) ≪⊗≫
    -- d2: the letter enters the back frame
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc W X Y)) ((assocInvNat (𝟙 Z) (𝟙 W) (braid X Y)).symm) ≪⊗≫
    -- d3
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)) ≫ (𝟙 Z ⊗ₘ assoc W X Y) ≫ (𝟙 Z ⊗ₘ (𝟙 W ⊗ₘ braid X Y))) (whiskerRightIso ((whiskerLeftEquivCounit Z (assocCounit W Y X)).symm) (assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d4: the letter passes the strand `W` (Yang–Baxter under `Z ⊗ −`)
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W)) (whiskerRightIso ((tensorLeftIso₆₆ Z (breenFramedIsoMirror X Y W)).symm) ((𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d5: the frame between the two strands
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W)) (whiskerRightIso ((pentagonator Z X Y W).symm) ((𝟙 Z ⊗ₘ assocInv X Y W) ≫ (𝟙 Z ⊗ₘ (braid X Y ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d6
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W) (whiskerRightIso ((whiskerLeftEquivUnit Z (assocUnit X Y W)).symm) ((𝟙 Z ⊗ₘ (braid X Y ⊗ₘ 𝟙 W)) ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d7: the letter passes the middle associator
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W)) (whiskerRightIso ((assocNat (𝟙 Z) (braid X Y) (𝟙 W)).symm) ((𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d8
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫ (assoc Z X Y ⊗ₘ 𝟙 W) ≫ ((𝟙 Z ⊗ₘ braid X Y) ⊗ₘ 𝟙 W)) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit Z Y X) W).symm) (assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d9: the letter passes the strand `Z` (Yang–Baxter under `− ⊗ W`)
    whiskerLeftIso (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W) (whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirror X Y Z) W).symm) ((assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d10: the front frame
    whiskerLeftIso (assoc X Y (Z ⊗ W)) (whiskerRightIso (pentRev X Y Z W) (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d11
    whiskerRightIso ((assocUnit X Y (Z ⊗ W)).symm) (assocInv (X ⊗ Y) Z W ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ≪⊗≫
    -- d12: the letter leaves the front frame
    whiskerRightIso ((assocInvNat (braid X Y) (𝟙 Z) (𝟙 W)).symm) ((assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ≪⊗≫
    -- d13
    whiskerRightIso (tensorIdRight (braid X Y) Z W) (assocInv (Y ⊗ X) Z W ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X)) ≪⊗≫
    -- d14a
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assocInv (Y ⊗ X) Z W ≫ (assoc Y X Z ⊗ₘ 𝟙 W)) (whiskerRightIso (assocUnit Y (X ⊗ Z) W) (((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d14b
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W))) (whiskerRightIso ((pentVar₂ Y X Z W).symm) (assocInv Y (X ⊗ Z) W ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ (assoc Z Y X ⊗ₘ 𝟙 W) ≫ assoc Z (Y ⊗ X) W ≫ (𝟙 Z ⊗ₘ assoc Y X W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d15
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ assocInv Y (X ⊗ Z) W ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W)) (whiskerRightIso (pentagonator Z Y X W) ((𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X)) ≫ (𝟙 Z ⊗ₘ assoc W Y X) ≫ assocInv Z W (Y ⊗ X))) ≪⊗≫
    -- d16
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ assocInv Y (X ⊗ Z) W ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 W) ≫ (assocInv Y Z X ⊗ₘ 𝟙 W) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ assoc (Z ⊗ Y) X W ≫ assoc Z Y (X ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 Y ⊗ₘ braid X W)) ≫ (𝟙 Z ⊗ₘ assocInv Y W X) ≫ (𝟙 Z ⊗ₘ (braid Y W ⊗ₘ 𝟙 X))) (pentVar₁Mirror Z W Y X) ≪⊗≫
  Iso.refl _

/-- `(braidNat (braid X Y) (𝟙 (Z ⊗ W)))⁻¹` between the opened block braidings: `b_{X⊗Y,Z⊗W}` closed from its right-block-first opening
(`blockBraidFramedIso X Y Z W`, `blockBraidOpenR X Y Z W`), the pseudonaturality cell inverted, `b_{Y⊗X,Z⊗W}` opened right-block-first. -/
def blockBraidSlideFstOpen (X Y Z W : B) :
    (blockBraidFront X Y Z W ≫ blockBraidWordR X Y Z W ≫ blockBraidBack X Y Z W) ≫ (𝟙 (Z ⊗ W) ⊗ₘ braid X Y) ≅
      (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ (blockBraidFront Y X Z W ≫ blockBraidWordR Y X Z W ≫ blockBraidBack Y X Z W) :=
  whiskerRightIso
      (blockBraidFramedIso X Y Z W ≪≫
        whiskerLeftIso (blockBraidFront X Y Z W)
          (whiskerRightIso (blockBraidOpenR X Y Z W) (blockBraidBack X Y Z W))).symm
      (𝟙 (Z ⊗ W) ⊗ₘ braid X Y) ≪≫
    (braidNat (braid X Y) (𝟙 (Z ⊗ W))).symm ≪≫
    whiskerLeftIso (braid X Y ⊗ₘ 𝟙 (Z ⊗ W))
      (blockBraidFramedIso Y X Z W ≪≫
        whiskerLeftIso (blockBraidFront Y X Z W)
          (whiskerRightIso (blockBraidOpenR Y X Z W) (blockBraidBack Y X Z W)))

/-- **N-d.** The pseudonaturality cell of the braiding at `(b_{X,Y}, U_{Z⊗W})` between the right-block-first openings is the explicit chain
`blockBraidSlideFstPath X Y Z W`.

**Source.** The agents' statement (region N of (u6), G1). Its content is Stay's modification axiom of the hexagon `R`
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1122–1180; the class field `hexagonR_naturality`) at `(b_{X,Y}, U_Z, U_W)`.

**Proof (complete, in words).** (1) Unit constraint. By `braidNat_natural` at the 2-cell `(𝟙, ι_{Z,W})`, `braidNat (braid X Y) (𝟙 (Z ⊗ W))`
is `braidNat (braid X Y) (𝟙 Z ⊗ₘ 𝟙 W)` between `tensorIdRight (braid X Y) Z W` and `tensorIdLeft Z W (braid X Y)`: the cells d13 and d1.
(2) Frames. `blockBraidFramedIso X Y Z W` inserts three unit/counit pairs of `a` on each side of `b_{X⊗Y,Z⊗W}`, and
`blockBraidOpenR = blockBraidFramedToHalfR ≪≫ blockBraidHalfRToWordR` opens it by `(pentVar₂ Z W X Y)⁻¹`, `(pentVar₁ X Y Z W)⁻¹` and
`hexR (X ⊗ Y) Z W`; likewise at `(Y, X, Z, W)` with `hexR (Y ⊗ X) Z W`. (3) The hexagon's modification axiom,
`braidNat_block_passes_fst_eq_strands (braid X Y) Z W` (BrickSlideBlockFst): between `hexR (Y ⊗ X) Z W` and `(hexR (X ⊗ Y) Z W)⁻¹`, which
cancel the two `hexR` of step (2), the slide is `whiskerNatRight (braidNat (braid X Y) (𝟙 Z)) (𝟙 W)` and
`whiskerNatLeft (𝟙 Z) (braidNat (braid X Y) (𝟙 W))` with the three `a`-squares at the letter (d2, d7, d12 after the frames are moved:
`assocNat`/`assocInvNat` squares of the same letter are mates). (4) Each strand slide is the kit's Yang–Baxter cell by definition:
`breenFramedIsoMirror X Y V = (hexSVarFirst Y X V)⁻¹ ; a• ◁ braidNat (braid X Y) (𝟙 V) ▷ a• ; hexSVarLast X Y V`
(`Weak/SyllepsisYangBaxterMirror`) for `V = Z`, `W`; transported along `− ⊗ W`, `Z ⊗ −` by the pseudofunctor `⊗` (the `trWhisk`/`tlWhisk`
calculus of BrickYangBaxterTransport) the two strand slides are `tensorRightIso₆₆ (breenFramedIsoMirror X Y Z) W` and
`tensorLeftIso₆₆ Z (breenFramedIsoMirror X Y W)` between the transported variations: d9 and d4. (5) The transported variations are
`tensorRightIso₃₃ (hexS · · Z) W` and `tensorLeftIso₃₃ Z (hexS · · W)` with one unit or counit of `a` inserted (`hexSVarFirst`,
`hexSVarLast` unfolded); they cancel the same cells of `blockBraidHalfRToWordR X Y Z W` (closing) and `… Y X Z W` (opening). (6) What is
left are constraint cells: the unit/counit pairs, cancelled by the triangle identities of `a ⊣ a•` and their transports
(AssocEquivTriangles) down to d3, d6, d8, d11, d14a; and the pentagon mates `pentVar₁`, `pentVar₂`, `pentVar₃` of the closing and the
opening, which after their units and counits are cancelled are d0, d5, d10, d14b, d15, d16 (all are mates of the pentagonator or of
`pentRev`; `varSrcFirst`, `varTgtLast`, `fullMate` unfolded). In the form of Region6fT21 (chains in Cayley normal form over
`HeadAction`): bridge lemmas for `blockBraidFramedIso`, `blockBraidOpenR`, `breenFramedIsoMirror`, the pentagon mates, with step (3) as
the one rule; then exchanges, inverse pairs and zigzags only. -/
theorem blockBraidSlideFstOpen_eq_path (X Y Z W : B) :
    blockBraidSlideFstOpen X Y Z W = blockBraidSlideFstPath X Y Z W := by
  have hO : blockBraidSlideFstOpen X Y Z W = blockBraidSlideFstOpenTop X Y Z W := blockBraidSlideFst_open_top X Y Z W
  have hP : blockBraidSlideFstPath X Y Z W = blockBraidSlideFstDPathT0 X Y Z W := rfl
  have hl := blockBraidSlideFst_path_bridge X Y Z W
  have hr := blockBraidSlideFst_open_bridge X Y Z W
  rw [blockBraidSlideFst_chain_eq X Y Z W] at hl
  rw [hO, hP]
  exact hr.trans hl.symm

end BraidedMonoidalBicategory

end Cattrace
