import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a0P3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1c

/-!
# Region 6f₅a₀/H1: the head of the path `P1` — `cyclicShiftBHead₁ : Word₀ ≅ Word₅` (ten moves)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.6.P0 M-(B), P0_M_B_REGIONS.md block B0's output,
P0_M_B_PATHS.md P1 moves 0–9). The path `P1` of the (B) derivation is `cyclicShiftBHead₁ ≪≫ cyclicShiftRedWord₅` (RB's Region6f4f); its head runs
from the fully opened `Word₀ = S'×S · R×S · S'×R' · R×R' | R×S' · R'×S' · S×S'` to the fully opened `Word₅ = S×R' · S'×R' · R×R' | R×S' · R'×S' · R×S · R'×S`
by the moves (0-indexed positions in the crossing word)

* `U(S,R')@7` — `cyclicShiftBPairOpen` at the end of `Word₀` (Region6f5a0P3);
* `Y1 = YBi(S;R',S')@5` — `(breenFramedIsoMirror S R' S').symm` under `− ⊗ R`: `R'×S' · S×S' · S×R' ↦ S×R' · S×S' · R'×S'`;
* `F@4` — `(braidInterchange S R R' S').symm`: `S×R'` before `R×S'`;
* `F@1` — `braidInterchange R S' S R'`: `R×S` after `S'×R'`;
* `YB(R;S,R')@2` — `breenFramedIsoMirror R S R'` under `− ⊗ S'`: `R×S · R×R' · S×R' ↦ S×R' · R×R' · R×S`;
* `YB(R;S,S')@4` — `breenFramedIsoMirror R S S'` under `R' ⊗ −`: `R×S · R×S' · S×S' ↦ S×S' · R×S' · R×S`;
* `F@6` — `(braidInterchange R' R S' S).symm`: `R'×S'` before `R×S`;
* `YB(S';S,R')@0` — `breenFramedIsoMirror S' S R'` under `R ⊗ −`: `S'×S · S'×R' · S×R' ↦ S×R' · S'×R' · S'×S`;
* `F@2` — `(braidInterchange R S' R' S).symm`: `R×R'` before `S'×S`;
* `K(S',S)@3` — `whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)`,

each cell framed as the brick states it (the Yang–Baxter cells by the six-letter tensorators of Region6f1a), with the frame cells between
(`pentVar₁`, `pentVar₂`, `pentVar₄`, `pentRev`, `assocNat`/`assocInvNat` at a crossing, `tensorIdLeft/Right`, units and counits of `a ⊣ a•`),
ending exactly at `cyclicShiftOpenWord₅` so that RB's `cyclicShiftRedWord₅` composes. The intermediate words `cyclicShiftBHW₁ … cyclicShiftBHW₉`
are abbrevs; every step is a definition (typechecking only).

Block B0 (Region6f5b, SU2) is `NF(P') ≪≫ cyclicShiftSixV3 = cyclicShiftBHead₁`; block B1.1–B1.3 (Region6f5c, LA) starts from
`cyclicShiftBHead₁ ≪≫ cyclicShiftRedWord₅`. Mirror (BB): the mirror moves with `breenFramedIso`, the strands exchanged.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `P1`'s word after `U(S,R')@7` and the frames: the pair's `S×R'` as `(S' ⊗ b_{S,R'}) ⊗ R` with `a•_{S',R',S} ⊗ R` after it (Y1's form). -/
abbrev cyclicShiftBHW₁ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫
    (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫
    assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫
    ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫
    (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫
    (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)

/-- Step 1: the pair opens (`cyclicShiftBPairOpen`), `pentVar₂ S' S R' R` and a unit bring the frame to `(a_{S',S,R'} ⊗ R) ⊙ a_{S',S⊗R',R}`,
`a` passes `S×R'` (`assocNat`), a unit inserts `a•_{S',R',S} ⊗ R ⊙ a_{S',R',S} ⊗ R`. -/
def cyclicShiftBHStep₁ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftBHW₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftOpenWord₀ R R' S S') (cyclicShiftBPairOpen R R' S S') ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≫
        blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R)
      (whiskerRightIso (pentVar₂ S' S R' R)
        ((𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≫
        blockStrandWord S R' R S')
      (whiskerRightIso (assocUnit (S' ⊗ S) R' R).symm
        ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫
          (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≫
        blockStrandWord S R' R S' ≫ (assoc S' S R' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocNat (𝟙 S') (braid S R') (𝟙 R)).symm
        ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≫
        blockStrandWord S R' R S' ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R))
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R' S) R).symm
        (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

/-- `P1`'s word after `Y1`: `S'×S · R×S · S'×R' · R×R' · R×S' | S×R' · S×S' · R'×S' | R'×S`. -/
abbrev cyclicShiftBHW₂ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫
    (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫
    assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫
    (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫
    (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)

/-- Step 2 = `Y1`: `(breenFramedIsoMirror S R' S').symm` under `− ⊗ R` on `R'×S' · S×S' · S×R'`. -/
def cyclicShiftBHStep₂ (R R' S S' : B) : cyclicShiftBHW₁ R R' S S' ≅ cyclicShiftBHW₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≫
        (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)
      (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror S R' S').symm R)
        ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _


/-- The `f'`-letters `L1 … L14` (`blockBraidFront ⊙ blockBraidWordR ⊙ blockBraidBack` at `R S' S R'`), the prefix of the first far move. -/
abbrev cyclicShiftBHPre₁₄ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S ⊗ R') ⊗ (R ⊗ S') :=
  blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R'

/-- The tail after `Y1`'s letters: `R'×S' | R'×S` with their frames (unchanged by Steps 3–7). -/
abbrev cyclicShiftBHRest (R R' S S' : B) : ((R' ⊗ S) ⊗ S') ⊗ R ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)

/-- `P1`'s word after `F@4`: `S'×S · R×S · S'×R' · R×R' | S×R' · R×S' · S×S' · R'×S' | R'×S`. -/
abbrev cyclicShiftBHW₃ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  cyclicShiftBHPre₁₄ R R' S S' ≫ (braid S R' ⊗ₘ 𝟙 (R ⊗ S')) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S'

/-- Step 3 = `F@4`: `a`/`a•` pass the two crossings (`assocNat`, `assocInvNat` with the unit constraints), `pentRev S R' S' R` and a unit remove the
frame between them, then `(braidInterchange S R R' S').symm`. -/
def cyclicShiftBHStep₃ (R R' S S' : B) : cyclicShiftBHW₂ R R' S S' ≅ cyclicShiftBHW₃ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S')
      (whiskerRightIso (assocNat (𝟙 S) (𝟙 R') (braid R S')).symm
        ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫
          cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S')
      (whiskerRightIso (tensorIdLeft S R' (braid R S'))
        (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫
          cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R))
      (whiskerRightIso (pentRev S R' S' R) (((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S'))
      (whiskerRightIso (assocUnit S R' (S' ⊗ R)).symm
        (assocInv (S ⊗ R') S' R ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S'))
      (whiskerRightIso (assocInvNat (braid S R') (𝟙 S') (𝟙 R)).symm (cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S'))
      (whiskerRightIso (tensorIdRight (braid S R') S' R) (assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₄ R R' S S')
      (whiskerRightIso (braidInterchange S R R' S').symm (assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S')) ≪⊗≫
    Iso.refl _

/-- The `f'`-letters `L1 … L5` (through `a•_{R,S,S'} ⊗ R'`), the prefix of `F@1`. -/
abbrev cyclicShiftBHPre₅ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ ((R ⊗ S) ⊗ S') ⊗ R' :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')

/-- The letters after `S'×R'`'s frame in `P1`'s words after `F@4`: `R×R' | S×R' · R×S' · S×S' · R'×S' | R'×S`. -/
abbrev cyclicShiftBHQ (R R' S S' : B) : S ⊗ (R ⊗ (R' ⊗ S')) ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫
    (braid S R' ⊗ₘ 𝟙 (R ⊗ S')) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S'

/-- `P1`'s word after `F@1`: `S'×S · S'×R' · R×S · R×R' | S×R' · R×S' · S×S' · R'×S' | R'×S`. -/
abbrev cyclicShiftBHW₄ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  cyclicShiftBHPre₅ R R' S S' ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫
    cyclicShiftBHQ R R' S S'

/-- Step 4 = `F@1`: `a` passes `R×S` and `S'×R'` (`assocNat` with the unit constraints), then `braidInterchange R S' S R'`. -/
def cyclicShiftBHStep₄ (R R' S S' : B) : cyclicShiftBHW₃ R R' S S' ≅ cyclicShiftBHW₄ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₅ R R' S S')
      (whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R'))
        (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₅ R R' S S' ≫ assoc (R ⊗ S) S' R')
      (whiskerRightIso (tensorIdRight (braid R S) S' R')
        (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₅ R R' S S' ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')))
      (whiskerRightIso (assocNat (𝟙 S) (𝟙 R) (braid S' R')).symm (cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₅ R R' S S' ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')))
      (whiskerRightIso (tensorIdLeft S R (braid S' R')) (assoc S R (R' ⊗ S') ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₅ R R' S S' ≫ assoc (R ⊗ S) S' R')
      (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    Iso.refl _


/-- The letters before `R×S` in `P1`'s word after `F@1`: `S'×S · S'×R'` with their frames. -/
abbrev cyclicShiftBHPre₇ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (R ⊗ S) ⊗ (R' ⊗ S') :=
  cyclicShiftBHPre₅ R R' S S' ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R')

/-- The letters after `S×R'`'s frame: `R×S' · S×S' · R'×S' | R'×S`. -/
abbrev cyclicShiftBHQ' (R R' S S' : B) : (R' ⊗ S) ⊗ (R ⊗ S') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid R S') ≫ assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S'

/-- `P1`'s word after `YB(R;S,R')@2`: `S'×S · S'×R' · S×R' · R×R' · R×S | R×S' · S×S' · R'×S' | R'×S`. -/
abbrev cyclicShiftBHW₅ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  cyclicShiftBHPre₇ R R' S S' ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫
    ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫
    ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S'

/-- Step 5 = `YB(R;S,R')@2`: the frames bring `R×S · R×R' · S×R'` to `breenFramedIsoMirror R S R'`'s source under `− ⊗ S'` (`assocInvNat`/`assocNat`
at the crossings, `pentVar₂ S R R' S'`, `pentRev R S R' S'`, units), then the Yang–Baxter cell. -/
def cyclicShiftBHStep₅ (R R' S S' : B) : cyclicShiftBHW₄ R R' S S' ≅ cyclicShiftBHW₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S')
      (whiskerRightIso (tensorIdRight (braid R S) R' S').symm (assoc S R (R' ⊗ S') ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')))
      (whiskerRightIso (assocCounit (S ⊗ R) R' S').symm (assoc S R (R' ⊗ S') ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S')
      (whiskerRightIso (assocInvNat (braid R S) (𝟙 R') (𝟙 S')) (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ cyclicShiftBHQ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S')
      (whiskerRightIso (pentVar₂ S R R' S')
        ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫
          (braid S R' ⊗ₘ 𝟙 (R ⊗ S')) ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocUnit (S ⊗ R) R' S').symm
        ((assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫
          assoc (S ⊗ R') R S' ≫ (braid S R' ⊗ₘ 𝟙 (R ⊗ S')) ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')).symm
        (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (braid S R' ⊗ₘ 𝟙 (R ⊗ S')) ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫
        ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocUnit S (R' ⊗ R) S').symm
        ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (braid S R' ⊗ₘ 𝟙 (R ⊗ S')) ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫
        ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S')
      (whiskerRightIso (tensorIdRight (braid S R') R S').symm (cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫
        ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ (assocInv S R' R ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocNat (braid S R') (𝟙 R) (𝟙 S')).symm (cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S')
      (whiskerRightIso (assocUnit R S (R' ⊗ S'))
        (assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫
          (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assoc R S (R' ⊗ S'))
      (whiskerRightIso (pentRev R S R' S').symm
        (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫
          ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₇ R R' S S' ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S')
      (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S R') S') (assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    Iso.refl _


/-- The letters through `R×R'` in `P1`'s word after `YB(R;S,R')`: `S'×S · S'×R' · S×R' · R×R'` with their frames. -/
abbrev cyclicShiftBHPre₁₀ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ ((R' ⊗ R) ⊗ S) ⊗ S' :=
  cyclicShiftBHPre₇ R R' S S' ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫
    ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')

/-- The same, re-associated to `R' ⊗ (R ⊗ (S ⊗ S'))` for `YB(R;S,S')` under `R' ⊗ −`. -/
abbrev cyclicShiftBHPre₁₂ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ R' ⊗ (R ⊗ (S ⊗ S')) :=
  cyclicShiftBHPre₁₀ R R' S S' ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S')

/-- The tail `R'×S` with its frames (unchanged by Steps 3–9). -/
abbrev cyclicShiftBHTail (R R' S S' : B) : ((S' ⊗ R') ⊗ S) ⊗ R ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)

/-- `P1`'s word after `YB(R;S,S')@4`: `S'×S · S'×R' · S×R' · R×R' | S×S' · R×S' · R×S · R'×S' | R'×S`. -/
abbrev cyclicShiftBHW₆ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫
    (𝟙 R' ⊗ₘ assoc S' R S) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫
    (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S'

/-- Step 6 = `YB(R;S,S')@4`: the frames bring `R×S · R×S' · S×S'` to `breenFramedIsoMirror R S S'`'s source under `R' ⊗ −` (`assocNat`/`assocInvNat`
at the crossings, `pentVar₂ R' R S S'`, `pentRev R' S R S'`, `pentRev R' S S' R`, units and counits), then the Yang–Baxter cell. -/
def cyclicShiftBHStep₆ (R R' S S' : B) : cyclicShiftBHW₅ R R' S S' ≅ cyclicShiftBHW₆ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₀ R R' S S' ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid R S) ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocUnit R' (S ⊗ R) S')
        ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₀ R R' S S' ≫ (assoc R' R S ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocNat (𝟙 R') (braid R S) (𝟙 S'))
        (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₀ R R' S S')
      (whiskerRightIso (assocUnit (R' ⊗ R) S S')
        ((assoc R' R S ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ assocInv R' (S ⊗ R) S' ≫
          (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₀ R R' S S' ≫ assoc (R' ⊗ R) S S')
      (whiskerRightIso (pentVar₂ R' R S S').symm
        ((𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫
          cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')))
      (whiskerRightIso (whiskerLeftEquivCounit R' (assocUnit S R S').symm).symm
        (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S'))
      (whiskerRightIso (pentRev R' S R S') (assoc (R' ⊗ S) R S' ≫ cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫
        assocInv R' S (R ⊗ S'))
      (whiskerRightIso (assocCounit (R' ⊗ S) R S') (cyclicShiftBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫
        assocInv R' S (R ⊗ S'))
      (whiskerRightIso (tensorIdLeft R' S (braid R S')).symm (assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S'))
      (whiskerRightIso (assocInvNat (𝟙 R') (𝟙 S) (braid R S')).symm (assocInv (R' ⊗ S) S' R ≫ cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫
        (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')))
      (whiskerRightIso (pentRev R' S S' R).symm (cyclicShiftBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫
        (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S S') R)
        (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ (braid R S ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫
        (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid R S')) ≫ (𝟙 R' ⊗ₘ assocInv S S' R))
      (whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)).symm
        ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₂ R R' S S')
      (whiskerRightIso (tensorLeftIso₆₆ R' (breenFramedIsoMirror R S S'))
        (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letters through `R×S'` in `P1`'s word after `YB(R;S,S')`: `… S×S' · R×S'` with their frames. -/
abbrev cyclicShiftBHPre₁₆ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ R' ⊗ (S' ⊗ (R ⊗ S)) :=
  cyclicShiftBHPre₁₂ R R' S S' ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫
    (𝟙 R' ⊗ₘ assoc S' R S)

/-- `P1`'s word after `F@6`: `S'×S · S'×R' · S×R' · R×R' | S×S' · R×S' · R'×S' · R×S | R'×S`. -/
abbrev cyclicShiftBHW₇ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  cyclicShiftBHPre₁₆ R R' S S' ≫ assocInv R' S' (R ⊗ S) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫
    assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S'

/-- Step 7 = `F@6`: `pentRev R' S' S R`, `a•` passes the two crossings, then `(braidInterchange R' R S' S).symm`. -/
def cyclicShiftBHStep₇ (R R' S S' : B) : cyclicShiftBHW₆ R R' S S' ≅ cyclicShiftBHW₇ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₆ R R' S S' ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)))
      (whiskerRightIso (pentRev R' S' S R) (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₆ R R' S S')
      (whiskerRightIso (assocInvNat (𝟙 R') (𝟙 S') (braid R S))
        (assocInv (R' ⊗ S') S R ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₆ R R' S S' ≫ assocInv R' S' (R ⊗ S))
      (whiskerRightIso (tensorIdLeft R' S' (braid R S))
        (assocInv (R' ⊗ S') S R ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₆ R R' S S' ≫ assocInv R' S' (R ⊗ S) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid R S))
      (whiskerRightIso (assocInvNat (braid R' S') (𝟙 S) (𝟙 R)).symm (cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₆ R R' S S' ≫ assocInv R' S' (R ⊗ S) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid R S))
      (whiskerRightIso (tensorIdRight (braid R' S') S R) (assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₆ R R' S S' ≫ assocInv R' S' (R ⊗ S))
      (whiskerRightIso (braidInterchange R' R S' S).symm (assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    Iso.refl _


/-- The letters from `S×S'` on in `P1`'s word after `F@6` (read from `R' ⊗ (R ⊗ (S ⊗ S'))`): `S×S' · R×S' · R'×S' · R×S | R'×S`. -/
abbrev cyclicShiftBHM (R R' S S' : B) : R' ⊗ (R ⊗ (S ⊗ S')) ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫
    assocInv R' S' (R ⊗ S) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S'

/-- The letters from `R×R'`'s frame on (read from `(R ⊗ (R' ⊗ S)) ⊗ S'`): `R×R' | S×S' · R×S' · R'×S' · R×S | R'×S`. -/
abbrev cyclicShiftBHN (R R' S S' : B) : (R ⊗ (R' ⊗ S)) ⊗ S' ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (assocInv R R' S ⊗ₘ 𝟙 S') ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S'

/-- `P1`'s word after `YB(S';S,R')@0`: `S×R' · S'×R' · S'×S · R×R' | S×S' · R×S' · R'×S' · R×S | R'×S`. -/
abbrev cyclicShiftBHW₈ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ cyclicShiftBHN R R' S S'

/-- Step 8 = `YB(S';S,R')@0`: the frames bring `S'×S · S'×R' · S×R'` to `breenFramedIsoMirror S' S R'`'s source under `R ⊗ −` (`assocInvNat` at the
crossings, `pentRev R S S' R'`, units and counits), then the Yang–Baxter cell. -/
def cyclicShiftBHStep₈ (R R' S S' : B) : cyclicShiftBHW₇ R R' S S' ≅ cyclicShiftBHW₈ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (assocInvNat (𝟙 R) (braid S' S) (𝟙 R')).symm
        ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫
          assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')))
      (whiskerRightIso (whiskerLeftEquivCounit R (assocUnit S S' R').symm).symm
        (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫
          (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R'))
      (whiskerRightIso (pentRev R S S' R')
        (assoc (R ⊗ S) S' R' ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫
          ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫
        assocInv R S (S' ⊗ R'))
      (whiskerRightIso (assocCounit (R ⊗ S) S' R')
        ((𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫
          ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫
        assocInv R S (S' ⊗ R'))
      (whiskerRightIso (tensorIdLeft R S (braid S' R')).symm
        (assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R'))
      (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm
        (assoc R S (R' ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫
        (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (assocCounit R S (R' ⊗ S'))
        ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫
        (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S'))
      (whiskerRightIso (assocInvNat (𝟙 R) (braid S R') (𝟙 S')).symm (cyclicShiftBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (tensorLeftIso₆₆ R (breenFramedIsoMirror S' S R')) (assocInv R (R' ⊗ S) S' ≫ cyclicShiftBHN R R' S S')) ≪⊗≫
    Iso.refl _

/-- `Word₅`'s first five letters: `S×R' · S'×R'` in their frames. -/
abbrev cyclicShiftBHPre₄' (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ R ⊗ (R' ⊗ (S' ⊗ S)) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S)

/-- `P1`'s word after `F@2`: `S×R' · S'×R' · R×R' · S'×S | S×S' · R×S' · R'×S' · R×S | R'×S`. -/
abbrev cyclicShiftBHW₉ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S') ≫
    cyclicShiftBHM R R' S S'

/-- Step 9 = `F@2`: `pentRev R R' S S'`, `a•` passes the two crossings, a counit, then `(braidInterchange R S' R' S).symm`. -/
def cyclicShiftBHStep₉ (R R' S S' : B) : cyclicShiftBHW₈ R R' S S' ≅ cyclicShiftBHW₉ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))
      (whiskerRightIso (pentRev R R' S S')
        (((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S')
      (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S' S))
        (assocInv (R ⊗ R') S S' ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S))
      (whiskerRightIso (tensorIdLeft R R' (braid S' S))
        (assocInv (R ⊗ R') S S' ≫ ((braid R R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
      (whiskerRightIso (assocInvNat (braid R R') (𝟙 S) (𝟙 S')).symm
        (assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))
      (whiskerRightIso (tensorIdRight (braid R R') S S')
        (assocInv (R' ⊗ R) S S' ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S')))
      (whiskerRightIso (assocCounit (R' ⊗ R) S S') (assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S))
      (whiskerRightIso (braidInterchange R S' R' S).symm (assoc R' R (S ⊗ S') ≫ cyclicShiftBHM R R' S S')) ≪⊗≫
    Iso.refl _

/-- The letters of `cyclicShiftBHM` after `S×S'`: `R×S' · R'×S' · R×S | R'×S` with their frames. -/
abbrev cyclicShiftBHM₂ (R R' S S' : B) : R' ⊗ (R ⊗ (S' ⊗ S)) ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ assocInv R' S' (R ⊗ S) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫
    (𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S'

/-- `Word₅`'s first three letters. -/
abbrev cyclicShiftBHPre₃' (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ R ⊗ ((S' ⊗ R') ⊗ S) :=
  assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)

/-- `Word₅`'s first nine letters (through `a_{R',R,S'⊗S}`). -/
abbrev cyclicShiftBHPre₉' (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ R' ⊗ (R ⊗ (S' ⊗ S)) :=
  assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S)

/-- `Word₅`'s first fifteen letters (through `a_{S'⊗R',R,S}`). -/
abbrev cyclicShiftBHPre₁₅' (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ R') ⊗ (R ⊗ S) :=
  cyclicShiftBHPre₉' R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫
    (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S

/-- `Word₅` without `blockBraidBack R' R S' S` (its first nineteen letters). -/
abbrev cyclicShiftBHPre₁₉' (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ S' ⊗ ((S ⊗ R') ⊗ R) :=
  cyclicShiftBHPre₁₅' R R' S S' ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫
    (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))

/-- Step 10 = `K(S',S)@3` and the final frames: `a` passes `S×S'`, the kill `whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)`, then the frames of
`Word₅`'s own letters (`assocInvNat` at `S'×R'`, `R×S'`; `pentVar₁ R R' S' S`, `pentVar₁ R' S' R S`; `assocNat` at `R×R'`, `R'×S'`, `R×S`; `pentRev S' R' S R`;
`pentVar₄ S' S R' R`; units and counits). -/
def cyclicShiftBHStep₁₀ (R R' S S' : B) : cyclicShiftBHW₉ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S))
      (whiskerRightIso (assocNat (𝟙 R') (𝟙 R) (braid S S')).symm (cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S))
      (whiskerRightIso (tensorIdLeft R' R (braid S S')) (assoc R' R (S' ⊗ S) ≫ cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (whiskerRightIso (whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S' S)) (assoc R' R (S' ⊗ S) ≫ cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₃' R R' S S' ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))
      (whiskerRightIso (assocCounit R (R' ⊗ S') S).symm
        ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₃' R R' S S')
      (whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S))
        (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫
          cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₃' R R' S S' ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (pentVar₁ R R' S' S).symm
        ((braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₃' R R' S S' ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫
        assoc (R ⊗ R') S' S)
      (whiskerRightIso (tensorIdRight (braid R R') S' S).symm (assoc R' R (S' ⊗ S) ≫ cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₃' R R' S S' ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocNat (braid R R') (𝟙 S') (𝟙 S)).symm (assoc R' R (S' ⊗ S) ≫ cyclicShiftBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₉' R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)))
      (whiskerRightIso (assocCounit R' (S' ⊗ R) S).symm
        ((𝟙 R' ⊗ₘ assoc S' R S) ≫ assocInv R' S' (R ⊗ S) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫ assocInv (S' ⊗ R') S R ≫
          cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₉' R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S' S))
      (whiskerRightIso (assocInvNat (𝟙 R') (braid R S') (𝟙 S))
        (assoc R' (S' ⊗ R) S ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ assocInv R' S' (R ⊗ S) ≫ (braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫
          assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₉' R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S))
      (whiskerRightIso (pentVar₁ R' S' R S).symm
        ((braid R' S' ⊗ₘ 𝟙 (R ⊗ S)) ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₉' R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ S') R S)
      (whiskerRightIso (tensorIdRight (braid R' S') R S).symm
        ((𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₉' R R' S S' ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫
        (assocInv R' S' R ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocNat (braid R' S') (𝟙 R) (𝟙 S)).symm
        ((𝟙 (S' ⊗ R') ⊗ₘ braid R S) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₅' R R' S S' ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid R S))
      (whiskerRightIso (assocUnit S' R' (S ⊗ R)) (assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₅' R R' S S')
      (whiskerRightIso (tensorIdLeft S' R' (braid R S)).symm
        (assoc S' R' (S ⊗ R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₅' R R' S S')
      (whiskerRightIso (assocNat (𝟙 S') (𝟙 R') (braid R S))
        (assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₅' R R' S S' ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)))
      (whiskerRightIso (pentRev S' R' S R).symm (cyclicShiftBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₅' R R' S S' ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫
        assocInv S' (R' ⊗ S) R)
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R' S) R)
        (assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₅' R R' S S' ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R))
      (whiskerRightIso (assocCounit S' (R' ⊗ S) R)
        ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₉' R R' S S' ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R).symm ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₉' R R' S S' ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R)
      (whiskerRightIso (whiskerRightEquivUnit (assocUnit S' S R') R) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (cyclicShiftBHPre₁₉' R R' S S')
      (whiskerRightIso (pentVar₄ S' S R' R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- The head of `P1`: `Word₀ ≅ Word₅` by the ten moves (block B0's output; P0_M_B_PATHS.md P1 moves 0–9). -/
def cyclicShiftBHead₁ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  cyclicShiftBHStep₁ R R' S S' ≪≫ cyclicShiftBHStep₂ R R' S S' ≪≫ cyclicShiftBHStep₃ R R' S S' ≪≫ cyclicShiftBHStep₄ R R' S S' ≪≫
    cyclicShiftBHStep₅ R R' S S' ≪≫ cyclicShiftBHStep₆ R R' S S' ≪≫ cyclicShiftBHStep₇ R R' S S' ≪≫ cyclicShiftBHStep₈ R R' S S' ≪≫
    cyclicShiftBHStep₉ R R' S S' ≪≫ cyclicShiftBHStep₁₀ R R' S S'

end BraidedMonoidalBicategory
end Cattrace
