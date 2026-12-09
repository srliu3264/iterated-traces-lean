import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The two openings of a block braiding `b_{X⊗Y, Z⊗W}` agree (Stay's axiom (2,2) as a statement about openings)

DAG node `lem_block_braiding_two_openings_weak` (region 5 of the direct route for `lem_cyclic_shift_braiding_syllepsis_compat` and its
mirror; G1 hand CS, 2026-11-17). Over a braided monoidal bicategory in the FULLY WEAK sense (`Cattrace.BraidedMonoidalBicategoryWeak`,
`def_braided_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the axiom (2,2) "shuffling two
objects A, B into two objects C, D", l. 1508-1792; the field `shuffle_2_2`, `Cattrace.Bicategory.Monoidal.Weak.Braided`), for 0-cells
`X, Y, Z, W` the braiding of two blocks `b_{X⊗Y,Z⊗W}` has two full openings into the four single braidings `b_{Y,Z}, b_{Y,W}, b_{X,Z}, b_{X,W}`,
both starting from the FRAMED block braiding (the word the axiom's left side passes through)

  `blockBraidFramed = a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ b_{X⊗Y,Z⊗W} ⊙ a•_{Z⊗W,X,Y} ⊙ (a_{Z,W,X} ⊗ Y) ⊙ a_{Z,W⊗X,Y}`:

* `blockBraidOpenR` ("RIGHT BLOCK FIRST"): the pentagonator variations `π₂(Z,W,X,Y)⁻¹`, `π₁(X,Y,Z,W)⁻¹` (the axiom's L3, L2 inverted), the
  hexagon `R_{X⊗Y,Z,W}` (L1 inverted: the block `X ⊗ Y` past `Z`, then past `W`), `π₃(Z,X,Y,W)` (R1), then `S_{X,Y,Z} ⊗ W` and `Z ⊗ S_{X,Y,W}`
  (R2, R3: each block crossing opened into its two single crossings). Target `blockBraidWordR`, crossings in the order `Y/Z, X/Z, Y/W, X/W`.
* `blockBraidOpenL` ("LEFT BLOCK FIRST"): the hexagon `S_{X,Y,Z⊗W}` (L4: `Y` past the block `Z ⊗ W`, then `X` past it), then `X ⊗ R_{Y,Z,W}`
  and `R_{X,Z,W} ⊗ Y` with `π₄(X,Z,W,Y)` (R13, R14, R15 inverted). Target `blockBraidWordL`, crossings in the order `Y/Z, Y/W, X/Z, X/W`.
* `blockBraidDressing : blockBraidWordR ≅ blockBraidWordL`: the axiom's R4-R12 — the naturality of `a` at the single braidings, the unit
  constraints `tensorIdLeft`/`tensorIdRight`, the interchange `braidInterchange X Y Z W` of the two disjoint crossings `X/Z`, `Y/W`, and
  `π₁(X,Z,Y,W)`, `π₂(Z,X,W,Y)`.

CLAIM `blockBraiding_openLeft_eq_openRight`: `blockBraidOpenR ≪≫ blockBraidDressing = blockBraidOpenL`. It is Stay's axiom (2,2) rearranged:
`shuffle_2_2 X Y Z W` says `L1 ; L2 ; L3 ; L4 = R1 ; … ; R15` as 2-cells `P'' ⇒ Q''`; precomposing with `(L1 ; L2 ; L3)⁻¹` and postcomposing
with `(R13 ; R14 ; R15)⁻¹` gives the claim (every face invertible; the `⊗≫`-glue re-associated by `bicategory`). Nothing else is used.
Region 5 of the cyclic-shift nodes applies it at `(R, S', S, R')` to `f' = b_{R⊗S',S⊗R'}` (opened right-block-first by the vertical mate's
`R_1(R⊗S', S, R')`, left-block-first by `Θ_{S,R}`'s `S_{R,S',S⊗R'}`) and at `(R', R, S', S)` to `g' = b_{R'⊗R,S'⊗S}`; the mirror at the reversed
arguments. The exact 1-cell words are the axiom's own (`Weak/Braided.lean` l. 374-445), copied so that the proof is a rearrangement.

Conventions as in `Cattrace.Bicategory.Monoidal.Weak.Braided`: composition diagrammatic, `X ⊗ f := 𝟙 X ⊗ₘ f`, `a• = assocInv`; `≪⊗≫`
inserts the associators and unitors of `B` between the faces. Edge checks: `X = Y`, `Z = W` keep the two orders different (two words); the
one-object case is identities; quasistrict `B`: casts.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Openings

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The framed block braiding `a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ b_{X⊗Y,Z⊗W} ⊙ a•_{Z⊗W,X,Y} ⊙ (a_{Z,W,X} ⊗ Y) ⊙ a_{Z,W⊗X,Y}`
`: (X ⊗ (Y ⊗ Z)) ⊗ W → Z ⊗ ((W ⊗ X) ⊗ Y)`, the common source of the two openings (the word between the axiom's L3 and L4). -/
abbrev blockBraidFramed (X Y Z W : B) : (X ⊗ (Y ⊗ Z)) ⊗ W ⟶ Z ⊗ ((W ⊗ X) ⊗ Y) :=
  assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ braid (X ⊗ Y) (Z ⊗ W) ≫
    assocInv (Z ⊗ W) X Y ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y

/-- The axiom's source word `P'' = (a•_{X,Y,Z} ⊗ W) ⊙ (b_{X⊗Y,Z} ⊗ W) ⊙ a_{Z,X⊗Y,W} ⊙ (Z ⊗ b_{X⊗Y,W}) ⊙ (Z ⊗ a•_{W,X,Y})`: the block `X ⊗ Y`
past `Z`, then past `W` (the right-block-first opening at the block level). -/
abbrev blockBraidHalfR (X Y Z W : B) : (X ⊗ (Y ⊗ Z)) ⊗ W ⟶ Z ⊗ ((W ⊗ X) ⊗ Y) :=
  (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
    (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)

/-- The axiom's target word `Q'' = a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ (X ⊗ b_{Y,Z⊗W}) ⊙ a•_{X,Z⊗W,Y} ⊙ (b_{X,Z⊗W} ⊗ Y) ⊙ (a_{Z,W,X} ⊗ Y) ⊙ a_{Z,W⊗X,Y}`:
`Y` past the block `Z ⊗ W`, then `X` past it (the left-block-first opening at the block level). -/
abbrev blockBraidHalfL (X Y Z W : B) : (X ⊗ (Y ⊗ Z)) ⊗ W ⟶ Z ⊗ ((W ⊗ X) ⊗ Y) :=
  assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫ assocInv X (Z ⊗ W) Y ≫
    (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y

/-- The fully opened word in the right-block-first order, crossings `Y/Z, X/Z, Y/W, X/W` (the axiom's word after R3). -/
abbrev blockBraidWordR (X Y Z W : B) : (X ⊗ (Y ⊗ Z)) ⊗ W ⟶ Z ⊗ ((W ⊗ X) ⊗ Y) :=
  ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫
    assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫
    (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))

/-- The fully opened word in the left-block-first order, crossings `Y/Z, Y/W, X/Z, X/W` (the axiom's word before R13). -/
abbrev blockBraidWordL (X Y Z W : B) : (X ⊗ (Y ⊗ Z)) ⊗ W ⟶ Z ⊗ ((W ⊗ X) ⊗ Y) :=
  assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫
    (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫
    ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y

/-- The axiom's left side L1-L3, inverted: from the framed block braiding to `P''` — `π₂(Z,W,X,Y)⁻¹`, `π₁(X,Y,Z,W)⁻¹`, then the hexagon
`R_{X⊗Y,Z,W}` opening `b_{X⊗Y,Z⊗W}` into the block `X ⊗ Y` past `Z` then past `W`. -/
def blockBraidFramedToHalfR (X Y Z W : B) : blockBraidFramed X Y Z W ≅ blockBraidHalfR X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ braid (X ⊗ Y) (Z ⊗ W))
      (pentVar₂ Z W X Y).symm ≪⊗≫
    whiskerRightIso (pentVar₁ X Y Z W).symm
      (braid (X ⊗ Y) (Z ⊗ W) ≫ assoc Z W (X ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ≪⊗≫
    whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W)
      (whiskerRightIso (hexR (X ⊗ Y) Z W) (𝟙 Z ⊗ₘ assocInv W X Y)) ≪⊗≫
    Iso.refl _

/-- The axiom's R1-R3: from `P''` to the fully opened word in the right-block-first order — `π₃(Z,X,Y,W)`, then `S_{X,Y,Z} ⊗ W`
(`tensorRightIso₃₃`) and `Z ⊗ S_{X,Y,W}` (`tensorLeftIso₃₃`). -/
def blockBraidHalfRToWordR (X Y Z W : B) : blockBraidHalfR X Y Z W ≅ blockBraidWordR X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W)
      (whiskerLeftIso (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W)
        (whiskerRightIso (pentVar₃ Z X Y W) ((𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)))) ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexS X Y Z) W)
      (assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫ (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫
        (𝟙 Z ⊗ₘ assocInv W X Y)) ≪⊗≫
    whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≫
        assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W))
      (tensorLeftIso₃₃ Z (hexS X Y W)) ≪⊗≫
    Iso.refl _

/-- RIGHT BLOCK FIRST: the full opening of the framed `b_{X⊗Y,Z⊗W}` through `R_{X⊗Y,Z,W}` and then `S_{X,Y,Z} ⊗ W`, `Z ⊗ S_{X,Y,W}`. -/
def blockBraidOpenR (X Y Z W : B) : blockBraidFramed X Y Z W ≅ blockBraidWordR X Y Z W :=
  blockBraidFramedToHalfR X Y Z W ≪≫ blockBraidHalfRToWordR X Y Z W

/-- The axiom's L4: from the framed block braiding to `Q''` — the hexagon `S_{X,Y,Z⊗W}` opening `b_{X⊗Y,Z⊗W}` into `Y` past the block
`Z ⊗ W` then `X` past it. -/
def blockBraidFramedToHalfL (X Y Z W : B) : blockBraidFramed X Y Z W ≅ blockBraidHalfL X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W))
      (whiskerRightIso (hexS X Y (Z ⊗ W)) ((assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ≪⊗≫
    Iso.refl _

/-- The axiom's R13-R15, inverted: from `Q''` to the fully opened word in the left-block-first order — `π₄(X,Z,W,Y)⁻¹`, then
`R_{X,Z,W} ⊗ Y` (`tensorRightIso₃₃`) and `X ⊗ R_{Y,Z,W}` (`tensorLeftIso₃₃`). -/
def blockBraidHalfLToWordL (X Y Z W : B) : blockBraidHalfL X Y Z W ≅ blockBraidWordL X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)))
      (whiskerRightIso (pentVar₄ X Z W Y).symm
        ((braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ≪⊗≫
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
        (𝟙 X ⊗ₘ assoc Z W Y) ≫ assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y)
      (whiskerRightIso (tensorRightIso₃₃ (hexR X Z W) Y) (assoc Z (W ⊗ X) Y)) ≪⊗≫
    whiskerLeftIso (assoc X (Y ⊗ Z) W)
      (whiskerRightIso (tensorLeftIso₃₃ X (hexR Y Z W))
        (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫
          (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ≪⊗≫
    Iso.refl _

/-- LEFT BLOCK FIRST: the full opening of the framed `b_{X⊗Y,Z⊗W}` through `S_{X,Y,Z⊗W}` and then `X ⊗ R_{Y,Z,W}`, `R_{X,Z,W} ⊗ Y`. -/
def blockBraidOpenL (X Y Z W : B) : blockBraidFramed X Y Z W ≅ blockBraidWordL X Y Z W :=
  blockBraidFramedToHalfL X Y Z W ≪≫ blockBraidHalfLToWordL X Y Z W

/-- The axiom's R4-R12: the dressing from the right-block-first word to the left-block-first word — the naturality of `a` at
`(b_{X,Z}, U_Y, U_W)` with `tensorIdRight` (R4), at `(U_Z, U_X, b_{Y,W})` with `tensorIdLeft` (R5), the interchange `braidInterchange X Y Z W`
of the disjoint crossings `X/Z` and `Y/W` (R6), `π₁(X,Z,Y,W)` (R7), `π₂(Z,X,W,Y)` (R8), the naturality of `a` at `(U_X, b_{Y,Z}, U_W)` (R9) and
at `(U_Z, b_{X,W}, U_Y)` (R10), `tensorIdLeft` with the naturality of `a•` at `(U_X, U_Z, b_{Y,W})` (R11), `tensorIdRight` with the naturality
of `a•` at `(b_{X,Z}, U_W, U_Y)` (R12). No hexagon, no braiding axiom. -/
def blockBraidDressing (X Y Z W : B) : blockBraidWordR X Y Z W ≅ blockBraidWordL X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- R4
    whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W)
      (whiskerLeftIso (assocInv X Z Y ⊗ₘ 𝟙 W)
        (whiskerRightIso
          (assocNat (braid X Z) (𝟙 Y) (𝟙 W) ≪≫ whiskerLeftIso (assoc (X ⊗ Z) Y W) (tensorIdRight (braid X Z) Y W))
          (assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫
            (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))))) ≪⊗≫
    -- R5
    whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Z) Y W ≫
        (braid X Z ⊗ₘ 𝟙 (Y ⊗ W)))
      (whiskerRightIso
        ((assocNat (𝟙 Z) (𝟙 X) (braid Y W)).symm ≪≫
          whiskerRightIso (tensorIdLeft Z X (braid Y W)) (assoc Z X (W ⊗ Y)))
        ((𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ≪⊗≫
    -- R6
    whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ (assocInv X Z Y ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Z) Y W)
      (whiskerRightIso (braidInterchange X Y Z W)
        (assoc Z X (W ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ≪⊗≫
    -- R7
    whiskerLeftIso ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W)
      (whiskerRightIso (pentVar₁ X Z Y W)
        ((𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assoc Z X (W ⊗ Y) ≫
          (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ≪⊗≫
    -- R8
    whiskerLeftIso (((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ≫ assoc X (Z ⊗ Y) W ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫
        assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)))
      (whiskerRightIso (pentVar₂ Z X W Y) (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ≪⊗≫
    -- R9
    whiskerRightIso (assocNat (𝟙 X) (braid Y Z) (𝟙 W))
      ((𝟙 X ⊗ₘ assoc Z Y W) ≫ assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫
        (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
        assoc Z (X ⊗ W) Y ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ≪⊗≫
    -- R10
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫
        assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫
        assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y))
      (assocNat (𝟙 Z) (braid X W) (𝟙 Y)).symm ≪⊗≫
    -- R11
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W))
      (whiskerRightIso
        (whiskerLeftIso (assocInv X Z (Y ⊗ W)) (tensorIdLeft X Z (braid Y W)).symm ≪≫
          (assocInvNat (𝟙 X) (𝟙 Z) (braid Y W)).symm)
        ((braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
          ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ≪⊗≫
    -- R12
    whiskerLeftIso (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫
        (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ assocInv X Z (W ⊗ Y))
      (whiskerRightIso
        (whiskerRightIso (tensorIdRight (braid X Z) W Y).symm (assocInv (Z ⊗ X) W Y) ≪≫
          assocInvNat (braid X Z) (𝟙 W) (𝟙 Y))
        ((assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ≪⊗≫
    Iso.refl _

end Openings

section Theorem

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- DAG node `lem_block_braiding_two_openings_weak`, the CLAIM: the two full openings of the framed block braiding `b_{X⊗Y,Z⊗W}` agree,
`blockBraidOpenR ≪≫ blockBraidDressing = blockBraidOpenL`.

**Proof (the node's steps; carried out below).** Stay's axiom (2,2), the field `shuffle_2_2 X Y Z W` (`Weak/Braided.lean` l. 374), is the
equation `L1 ⊗≫ L2 ⊗≫ L3 ⊗≫ L4 = R1 ⊗≫ … ⊗≫ R15` of 2-cells `blockBraidHalfR ⇒ blockBraidHalfL`. Here `blockBraidFramedToHalfR =
(L1 ⊗≫ L2 ⊗≫ L3)⁻¹`, `blockBraidHalfRToWordR = R1 ⊗≫ R2 ⊗≫ R3`, `blockBraidDressing = R4 ⊗≫ … ⊗≫ R12`, `blockBraidFramedToHalfL = L4`
and `blockBraidHalfLToWordL = (R13 ⊗≫ R14 ⊗≫ R15)⁻¹`, each face the axiom's (as an `Iso`, `whiskerLeftIso`/`whiskerRightIso` for `◁`/`▷`).
Precompose the axiom with `(L1 ⊗≫ L2 ⊗≫ L3)⁻¹` and postcompose with `(R13 ⊗≫ R14 ⊗≫ R15)⁻¹`: the left side becomes
`blockBraidOpenL.hom`, the right side `blockBraidOpenR.hom ≫ blockBraidDressing.hom`; the `⊗≫`-glue of the axiom and the `≪⊗≫`-glue of the
definitions differ by the associators of `B` only, closed by `bicategory` (`Iso.ext`, unfold the five definitions, `rw [← shuffle_2_2]`
on the re-associated left side). No other axiom. -/
theorem blockBraiding_openLeft_eq_openRight (X Y Z W : B) :
    blockBraidOpenR X Y Z W ≪≫ blockBraidDressing X Y Z W = blockBraidOpenL X Y Z W := by
  have h := BraidedMonoidalBicategoryWeak.shuffle_2_2 X Y Z W
  -- the axiom's left side is `(L1 ⊗≫ L2 ⊗≫ L3) ⊗≫ L4 = framedToHalfR.inv ≫ framedToHalfL.hom`
  have hA : (blockBraidFramedToHalfR X Y Z W).inv ≫ (blockBraidFramedToHalfL X Y Z W).hom =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
            (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR (X ⊗ Y) Z W).inv ▷ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
        (pentVar₁ X Y Z W).hom ▷
          (braid (X ⊗ Y) (Z ⊗ W) ≫ assoc Z W (X ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ assocInv X Y (Z ⊗ W) ◁ braid (X ⊗ Y) (Z ⊗ W) ◁
          (pentVar₂ Z W X Y).hom ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁
          ((hexS X Y (Z ⊗ W)).hom ▷ ((assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
            assocInv X (Z ⊗ W) Y ≫ (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫
            assoc Z (W ⊗ X) Y) := by
    simp only [blockBraidFramedToHalfR, blockBraidFramedToHalfL, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
      whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  -- the axiom's right side is `R1 ⊗≫ … ⊗≫ R15 = halfRToWordR.hom ≫ dressing.hom ≫ halfLToWordL.inv`
  have hB : (blockBraidHalfRToWordR X Y Z W).hom ≫ (blockBraidDressing X Y Z W).hom ≫
      (blockBraidHalfLToWordL X Y Z W).inv =
      𝟙 ((assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ≫ assoc Z (X ⊗ Y) W ≫
            (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
        (assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁
          ((pentVar₃ Z X Y W).hom ▷ ((𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y))) ⊗≫
        (tensorRightIso₃₃ (hexS X Y Z) W).hom ▷
          (assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫
            (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁
          assoc (Z ⊗ X) Y W ◁ assoc Z X (Y ⊗ W) ◁ (tensorLeftIso₃₃ Z (hexS X Y W)).hom ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁
          (((assocNat (braid X Z) (𝟙 Y) (𝟙 W)).hom ≫
              assoc (X ⊗ Z) Y W ◁ (tensorIdRight (braid X Z) Y W).hom) ▷
            (assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫
              (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁
          (braid X Z ⊗ₘ 𝟙 (Y ⊗ W)) ◁
          (((assocNat (𝟙 Z) (𝟙 X) (braid Y W)).inv ≫
              (tensorIdLeft Z X (braid Y W)).hom ▷ assoc Z X (W ⊗ Y)) ▷
            ((𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁
          ((braidInterchange X Y Z W).hom ▷
            (assoc Z X (W ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁
          ((pentVar₁ X Z Y W).hom ▷
            ((𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assoc Z X (W ⊗ Y) ≫
              (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ assoc X (Z ⊗ Y) W ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
          assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁
          ((pentVar₂ Z X W Y).hom ▷ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ⊗≫
        (assocNat (𝟙 X) (braid Y Z) (𝟙 W)).hom ▷
          ((𝟙 X ⊗ₘ assoc Z Y W) ≫ assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫
            (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
            assoc Z (X ⊗ W) Y ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))) ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
          assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁
          assocInv (Z ⊗ X) W Y ◁ (assoc Z X W ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (braid X W) (𝟙 Y)).inv ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
          ((assocInv X Z (Y ⊗ W) ◁ (tensorIdLeft X Z (braid Y W)).inv ≫
              (assocInvNat (𝟙 X) (𝟙 Z) (braid Y W)).inv) ▷
            ((braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫
              ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁
          (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ◁ assocInv X Z (W ⊗ Y) ◁
          (((tensorIdRight (braid X Z) W Y).inv ▷ assocInv (Z ⊗ X) W Y ≫
              (assocInvNat (braid X Z) (𝟙 W) (𝟙 Y)).hom) ▷
            ((assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
        assoc X (Y ⊗ Z) W ◁
          ((tensorLeftIso₃₃ X (hexR Y Z W)).inv ▷
            (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫
              (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁
          (𝟙 X ⊗ₘ assoc Z W Y) ◁ assocInv X Z (W ⊗ Y) ◁ assocInv (X ⊗ Z) W Y ◁
          ((tensorRightIso₃₃ (hexR X Z W) Y).inv ▷ assoc Z (W ⊗ X) Y) ⊗≫
        assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁
          ((pentVar₄ X Z W Y).hom ▷
            ((braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y)) ⊗≫
        𝟙 (assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ≫
            assocInv X (Z ⊗ W) Y ≫ (braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫
            assoc Z (W ⊗ X) Y) := by
    simp only [blockBraidHalfRToWordR, blockBraidDressing, blockBraidHalfLToWordL, Iso.trans_inv, Iso.symm_inv,
      Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  ext
  rw [← cancel_epi (blockBraidFramedToHalfR X Y Z W).inv, ← cancel_mono (blockBraidHalfLToWordL X Y Z W).inv]
  simp only [blockBraidOpenR, blockBraidOpenL, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id]
  rw [hB, hA, h]

end Theorem

end BraidedMonoidalBicategory

end Cattrace
