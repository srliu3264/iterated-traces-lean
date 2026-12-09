import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingTwoOpenings
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror.Left
import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror.Right
import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror.InverseChain
import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror.MirrorChainUnits
import Cattrace.Bicategory.Monoidal.Weak.BlockBraidingDressingMirror.MirrorChain

/-!
# BRK-Dᵐ: the dressing of the two openings is mirror-symmetric

Generic brick, statement module (G1 hand BB, 2026-12-02; designer CS2's fit of 2026-12-02: FIT as stated — home beside `BlockBraidingTwoOpenings`, the
binder and the namespace of `blockBraidDressing`; for `lem_cyclic_shift_braiding_syllepsis_compat_mirror`, region H3fᵐ, and for every mirror region
that unfolds a dressing). The dressing
`blockBraidDressing X Y Z W : blockBraidWordR X Y Z W ≅ blockBraidWordL X Y Z W` (`Cattrace.Bicategory.Monoidal.Weak.BlockBraidingTwoOpenings`, md5 104bc50a,
cells R4 … R12: two `a`-naturalities, the far move `braidInterchange X Y Z W`, `pentVar₁ X Z Y W`, `pentVar₂ Z X W Y`, two `a`-naturalities, two
`a•`-naturalities) enters the mirror chain as `(blockBraidDressing W Z Y X).symm` (landed Region5aᵐ: `cyclicShiftMirrorDressing₀`), which is NOT the letterwise
image of the lower dressing: the same kinds of cells in another order. This module states the comparison:

* `blockBraidDressingMirror X Y Z W` — the letterwise image of the BODY of `blockBraidDressing X Y Z W` (BB's `cs/s3/gm.py`: objects reversed,
  `assoc ↔ assocInv`, `assocNat f g h ↔ assocInvNat h g f`, `tensorIdLeft ↔ tensorIdRight`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`,
  `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`), from `blockBraidWordL W Z Y X` without its two outer associators to
  `a•_{W,Z⊗Y,X} ⊙ blockBraidWordR W Z Y X ⊙ a•_{Y,X⊗W,Z}`;
* `blockBraidDressing_symm_eq_mirror X Y Z W` (proved by G3 hand GR, 2026-12-02, text protocol: the two windows `BlockBraidingDressingMirror/Left`, `Right` over the bridges of
  `PentVarMirrorBridge` and `PentVarOneMirrorBridge`, the exchanges in `BlockBraidingDressingMirror/InverseChain`, `MirrorChainUnits`, `MirrorChain`): the inverse dressing at the reversed
  letters is the mirror whiskered by the two outer associators of `blockBraidWordL W Z Y X`, followed by the unit cell `(assocUnit W (Z ⊗ Y) X)⁻¹` on the
  pair `a a•` in front and the counit `assocCounit Y (X ⊗ W) Z` on the pair `a• a` at the end. (CS2 checked the words: the image of
  `blockBraidWordR X Y Z W` whiskered by `assoc W (Z ⊗ Y) X` in front and `assoc Y (X ⊗ W) Z` behind is `blockBraidWordL W Z Y X` letter for letter, and the
  image of `blockBraidWordL X Y Z W` is `assocInv W (Z ⊗ Y) X ≫ blockBraidWordR W Z Y X ≫ assocInv Y (X ⊗ W) Z`; the first `Iso.refl _` is literal.)

## The cells (CR's numbering R4 … R12 of `blockBraidDressing X Y Z W`; `Rk′` = the k-th cell of `blockBraidDressing W Z Y X`)

| k | cell of `blockBraidDressing X Y Z W` | its image, the cell of `blockBraidDressingMirror X Y Z W` | in the inverse dressing at `(W, Z, Y, X)` |
|---|---|---|---|
| R4 | `assocNat (braid X Z) (𝟙 Y) (𝟙 W) ≪≫ a ◁ tensorIdRight (braid X Z) Y W` | `assocInvNat (𝟙 W) (𝟙 Y) (braid Z X) ≪≫ a• ◁ tensorIdLeft W Y (braid Z X)` | = R11′⁻¹ |
| R5 | `(assocNat (𝟙 Z) (𝟙 X) (braid Y W)).symm ≪≫ tensorIdLeft Z X (braid Y W) ▷ a` | `(assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).symm ≪≫ tensorIdRight (braid W Y) X Z ▷ a•` | = R12′⁻¹ |
| R6 | `braidInterchange X Y Z W` | `(braidInterchange W Z Y X).symm` | = R6′⁻¹ |
| R7 | `pentVar₁ X Z Y W` | `pentVar₁Mirror W Y Z X` | against R7′⁻¹ = `(pentVar₁ W Y Z X).symm` |
| R8 | `pentVar₂ Z X W Y` | `pentVar₂Mirror Y W X Z` | against R8′⁻¹ = `(pentVar₂ Y W X Z).symm` |
| R9 | `assocNat (𝟙 X) (braid Y Z) (𝟙 W)` | `assocInvNat (𝟙 W) (braid Z Y) (𝟙 X)` | against R9′⁻¹ = `(assocNat (𝟙 W) (braid Z Y) (𝟙 X)).symm` |
| R10 | `(assocNat (𝟙 Z) (braid X W) (𝟙 Y)).symm` | `(assocInvNat (𝟙 Y) (braid W X) (𝟙 Z)).symm` | against R10′⁻¹ = `assocNat (𝟙 Y) (braid W X) (𝟙 Z)` |
| R11 | `a• ◁ (tensorIdLeft X Z (braid Y W)).symm ≪≫ (assocInvNat (𝟙 X) (𝟙 Z) (braid Y W)).symm` | `a ◁ (tensorIdRight (braid W Y) Z X).symm ≪≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).symm` | = R4′⁻¹ |
| R12 | `(tensorIdRight (braid X Z) W Y).symm ▷ a• ≪≫ assocInvNat (braid X Z) (𝟙 W) (𝟙 Y)` | `(tensorIdLeft Y W (braid Z X)).symm ▷ a ≪≫ assocNat (𝟙 Y) (𝟙 W) (braid Z X)` | = R5′⁻¹ |

So five cells are literally cells of the inverse dressing (R4ᵐ, R5ᵐ, R6ᵐ, R11ᵐ, R12ᵐ), in another order; R7ᵐ–R10ᵐ are the mirror pentagon variations and the
`a•`-squares at the middle crossings where the inverse dressing has the inverse variations and the `a`-squares.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **The mirror dressing**: the letterwise mirror of the body of `blockBraidDressing X Y Z W`, cell by cell in the landed mirror vocabulary (R4ᵐ … R12ᵐ in
the lower order; table in the module docstring): two `a•`-naturalities at the outer crossings, the far move as `(braidInterchange W Z Y X).symm`,
`pentVar₁Mirror W Y Z X`, `pentVar₂Mirror Y W X Z`, two `a•`-naturalities at the middle crossings, two `a`-naturalities. Source: `blockBraidWordL W Z Y X`
without its two outer associators (the image of `blockBraidWordR X Y Z W`); target: the image of `blockBraidWordL X Y Z W`. Every mirror region that
unfolds a dressing is generated from the lower one through this definition. -/
def blockBraidDressingMirror (X Y Z W : B) :
    (𝟙 W ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z) ≫ assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z) ≅
      assocInv W (Z ⊗ Y) X ≫ blockBraidWordR W Z Y X ≫ assocInv Y (X ⊗ W) Z :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 W ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) (whiskerLeftIso (𝟙 W ⊗ₘ assoc Y Z X) (whiskerRightIso (assocInvNat (𝟙 W) (𝟙 Y) (braid Z X) ≪≫ whiskerLeftIso (assocInv W Y (Z ⊗ X)) (tensorIdLeft W Y (braid Z X))) (assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z)))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X)) (whiskerRightIso ((assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).symm ≪≫ whiskerRightIso (tensorIdRight (braid W Y) X Z) (assocInv (Y ⊗ W) X Z)) ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X)) (whiskerRightIso ((braidInterchange W Z Y X).symm) (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) (whiskerRightIso (pentVar₁Mirror W Y Z X) ((braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (braid Z Y ⊗ₘ 𝟙 X)) ≫ assocInv W (Y ⊗ Z) X ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X)) (whiskerRightIso (pentVar₂Mirror Y W X Z) ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 W) (braid Z Y) (𝟙 X)) ((assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ assocInv Y (W ⊗ X) Z ≫ ((𝟙 Y ⊗ₘ braid W X) ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerLeftIso (assocInv W (Z ⊗ Y) X ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z)) (assocInvNat (𝟙 Y) (braid W X) (𝟙 Z)).symm ≪⊗≫
    whiskerLeftIso (assocInv W (Z ⊗ Y) X ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) (whiskerRightIso (whiskerLeftIso (assoc (W ⊗ Y) Z X) (tensorIdRight (braid W Y) Z X).symm ≪≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).symm) ((𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ (braid W X ⊗ₘ 𝟙 Z)) ≫ assocInv Y (X ⊗ W) Z)) ≪⊗≫
    whiskerLeftIso (assocInv W (Z ⊗ Y) X ≫ ((𝟙 W ⊗ₘ braid Z Y) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X) (whiskerRightIso (whiskerRightIso (tensorIdLeft Y W (braid Z X)).symm (assoc Y W (X ⊗ Z)) ≪≫ assocNat (𝟙 Y) (𝟙 W) (braid Z X)) ((𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ (braid W X ⊗ₘ 𝟙 Z)) ≫ assocInv Y (X ⊗ W) Z)) ≪⊗≫
    Iso.refl _

/-- **BRK-Dᵐ.** The inverse dressing at the reversed letters is the letterwise mirror of the dressing, framed: whiskered by the two outer associators of
`blockBraidWordL W Z Y X`, then `(assocUnit W (Z ⊗ Y) X)⁻¹` on the pair `a a•` in front and `assocCounit Y (X ⊗ W) Z` on the pair `a• a` at the end.

**Source.** `blockBraidDressing` (Weak/BlockBraidingTwoOpenings l. 144) read at `(X, Y, Z, W)` under the mirror dictionary and at `(W, Z, Y, X)` as it is;
the mirror chain's `cyclicShiftMirrorDressing₀` (CyclicShiftMirrorSyllepsisMate/Region5a) is built from `(blockBraidDressing R' S S' R).symm`.

**Suggested shape (CS2).** Prove `blockBraidDressing W Z Y X ≪≫ (the right side) = Iso.refl _` and cut the chain at the far move into two windows (CR's
H3f pattern, CyclicShiftSyllepsisMate/Region6fT23a–h).

**Proof plan (in words).** Write `(A, B, C, D) := (W, Z, Y, X)` and `Rk′` for the cells of `blockBraidDressing A B C D`, `Rkᵐ` for the cells of the mirror
(the images of the cells of `blockBraidDressing D C B A`). Read off the two definitions:
* R4ᵐ = R11′⁻¹ (the `a•`-square at `(U_A, U_C, b_{B,D})` with `tensorIdLeft`), R5ᵐ = R12′⁻¹ (the `a•`-square at `(b_{A,C}, U_D, U_B)` with `tensorIdRight`),
  R6ᵐ = R6′⁻¹ (the far move `braidInterchange A B C D`, inverted), R11ᵐ = R4′⁻¹, R12ᵐ = R5′⁻¹ (the `a`-squares at the outer crossings) — the SAME cells;
* R7ᵐ = `pentVar₁Mirror A C B D`, R8ᵐ = `pentVar₂Mirror C A D B`, R9ᵐ = the `a•`-square at `(U_A, b_{B,C}, U_D)`, R10ᵐ = the inverse `a•`-square at
  `(U_C, b_{A,D}, U_B)`, where the inverse dressing has R7′⁻¹ = `(pentVar₁ A C B D)⁻¹`, R8′⁻¹ = `(pentVar₂ C A D B)⁻¹`, R9′⁻¹, R10′⁻¹ = the `a`-squares
  at the same crossings.
So the mirror chain is `R11′⁻¹, R12′⁻¹, R6′⁻¹, R7ᵐ, R8ᵐ, R9ᵐ, R10ᵐ, R4′⁻¹, R5′⁻¹` and the inverse dressing `R12′⁻¹, R11′⁻¹, R10′⁻¹, R9′⁻¹, R8′⁻¹, R7′⁻¹, R6′⁻¹,
R5′⁻¹, R4′⁻¹`. Steps: (1) the first two cells and the last two cells agree up to the order of two cells on disjoint letters (`whisker_exchange`).
(2) the far move R6′⁻¹ acts on the two middle letters and commutes with R7–R10 (disjoint letters): move it to the end on the mirror side.
(3) what remains splits into a LEFT and a RIGHT identity on disjoint letters:
  LEFT  `a_{A,B⊗C,D} ◁ (pentVar₁Mirror A C B D ; a•-square at (U_A, b_{B,C}, U_D)) ; (assocUnit A (B ⊗ C) D)⁻¹ = (a-square at (U_A, b_{B,C}, U_D))⁻¹ ; (pentVar₁ A C B D)⁻¹`,
  RIGHT `(pentVar₂Mirror C A D B ; (a•-square at (U_C, b_{A,D}, U_B))⁻¹) ▷ a_{C,D⊗A,B} ; assocCounit C (D ⊗ A) B = a-square at (U_C, b_{A,D}, U_B) ; (pentVar₂ C A D B)⁻¹`.
Each is (i) the mate relation between the `a`- and the `a•`-square with one zigzag — SU2's `assocNat_inv_unitInv_eq_assocInvNat` (M1′,
CyclicShiftSyllepsisMate/BrickSlideBoundaryRAiK) and `assocInvNat_eq_counit_counitInv_assocNat` (M1, Region6f4b5k), which rest on
`assocInvNat_symm_eq_vmate_weak` — and (ii) the comparison of a mirror variation with the inverse variation through a unit cell:
`a_{A,C⊗B,D} ◁ pentVar₁Mirror A C B D ; η⁻¹ = (pentVar₁ A C B D)⁻¹` and its twin for `pentVar₂` (Weak/PentVarMirrorBridge,
CyclicShiftSyllepsisMate/PentRevVariationRoundTrips; do NOT cite `pentVar₂Mirror_hom_weak`). No hexagon, no Breen cell, no syllepsis enters. -/
theorem blockBraidDressing_symm_eq_mirror (X Y Z W : B) :
    (blockBraidDressing W Z Y X).symm =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso (blockBraidDressingMirror X Y Z W) (assoc Y (X ⊗ W) Z)) ≪⊗≫
        whiskerRightIso (assocUnit W (Z ⊗ Y) X).symm (blockBraidWordR W Z Y X ≫ assocInv Y (X ⊗ W) Z ≫ assoc Y (X ⊗ W) Z) ≪⊗≫
        whiskerLeftIso (blockBraidWordR W Z Y X) (assocCounit Y (X ⊗ W) Z) ≪⊗≫
        Iso.refl _ : blockBraidWordL W Z Y X ≅ blockBraidWordR W Z Y X) := by
  ext
  simp only [blockBraidDressing, blockBraidDressingMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom,
    Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z) ≫ assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z)) ◁ (((assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).inv ≫ (tensorIdRight (braid W Y) X Z).hom ▷ assocInv (Y ⊗ W) X Z) ▷ ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X)) ◁ (((assocInvNat (𝟙 W) (𝟙 Y) (braid Z X)).hom ≫ assocInv W Y (Z ⊗ X) ◁ (tensorIdLeft W Y (braid Z X)).hom) ▷ ((braid W Y ⊗ₘ 𝟙 (X ⊗ Z)) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X) ≫ (braid W Y ⊗ₘ 𝟙 (X ⊗ Z)) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z)) ◁ (assocNat (𝟙 Y) (braid W X) (𝟙 Z)).hom ⊗≫
        (assocNat (𝟙 W) (braid Z Y) (𝟙 X)).inv ▷ ((𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X) ≫ (braid W Y ⊗ₘ 𝟙 (X ⊗ Z)) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ assoc Y (W ⊗ X) Z ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ assoc W (Y ⊗ Z) X ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X) ≫ (braid W Y ⊗ₘ 𝟙 (X ⊗ Z))) ◁ ((pentVar₂ Y W X Z).inv ▷ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) ⊗≫
        ((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ◁ ((pentVar₁ W Y Z X).inv ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid Z X) ≫ (braid W Y ⊗ₘ 𝟙 (X ⊗ Z)) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X) ◁ ((braidInterchange W Z Y X).inv ▷ (assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X))) ◁ (((tensorIdLeft Y W (braid Z X)).inv ▷ assoc Y W (X ⊗ Z) ≫ (assocNat (𝟙 Y) (𝟙 W) (braid Z X)).hom) ▷ ((𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((assoc (W ⊗ Y) Z X ◁ (tensorIdRight (braid W Y) Z X).inv ≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).inv) ▷ (assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) := by
          bicategory
    _ = 𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z) ≫ assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X)) ◁ (((assocInvNat (𝟙 W) (𝟙 Y) (braid Z X)).hom ≫ assocInv W Y (Z ⊗ X) ◁ (tensorIdLeft W Y (braid Z X)).hom) ▷ (assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X)) ◁ (((assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).inv ≫ (tensorIdRight (braid W Y) X Z).hom ▷ assocInv (Y ⊗ W) X Z) ▷ ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X)) ⊗≫ (assocNat (𝟙 W) (braid Z Y) (𝟙 X)).inv ▷ ((𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X)) ⊗≫ ((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ◁ (pentVar₁ W Y Z X).inv ⊗≫ 𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X)) ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid Z X) ≫ (braid W Y ⊗ₘ 𝟙 (X ⊗ Z)) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X) ◁ ((braidInterchange W Z Y X).inv ▷ (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X)) ◁ (𝟙 (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫ (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z)) ◁ (assocNat (𝟙 Y) (braid W X) (𝟙 Z)).hom ⊗≫ (pentVar₂ Y W X Z).inv ▷ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)) ⊗≫ 𝟙 (assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((assoc (W ⊗ Y) Z X ◁ (tensorIdRight (braid W Y) Z X).inv ≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).inv) ▷ ((𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X) ◁ (((tensorIdLeft Y W (braid Z X)).inv ▷ assoc Y W (X ⊗ Z) ≫ (assocNat (𝟙 Y) (𝟙 W) (braid Z X)).hom) ▷ ((𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) :=
          blockBraidDressing_inv_chain_eq_windows X Y Z W
    _ = 𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z) ≫ assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X)) ◁ (((assocInvNat (𝟙 W) (𝟙 Y) (braid Z X)).hom ≫ assocInv W Y (Z ⊗ X) ◁ (tensorIdLeft W Y (braid Z X)).hom) ▷ (assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X)) ◁ (((assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).inv ≫ (tensorIdRight (braid W Y) X Z).hom ▷ assocInv (Y ⊗ W) X Z) ▷ ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X)) ⊗≫ assoc W (Z ⊗ Y) X ◁ ((𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ◁ (pentVar₁Mirror W Y Z X).hom) ⊗≫ assoc W (Z ⊗ Y) X ◁ ((assocInvNat (𝟙 W) (braid Z Y) (𝟙 X)).hom ▷ ((assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X)) ⊗≫ (assocUnit W (Z ⊗ Y) X).inv ▷ (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X) ⊗≫ 𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X)) ▷ ((𝟙 (W ⊗ Y) ⊗ₘ braid Z X) ≫ (braid W Y ⊗ₘ 𝟙 (X ⊗ Z)) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X) ◁ ((braidInterchange W Z Y X).inv ▷ (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X)) ◁ (𝟙 (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫ ((pentVar₂Mirror Y W X Z).hom ▷ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z)) ▷ assoc Y (X ⊗ W) Z ⊗≫ ((assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z)) ◁ (assocInvNat (𝟙 Y) (braid W X) (𝟙 Z)).inv) ▷ assoc Y (X ⊗ W) Z ⊗≫ (assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) ◁ (assocCounit Y (X ⊗ W) Z).hom ⊗≫ 𝟙 (assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((assoc (W ⊗ Y) Z X ◁ (tensorIdRight (braid W Y) Z X).inv ≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).inv) ▷ ((𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X) ◁ (((tensorIdLeft Y W (braid Z X)).inv ▷ assoc Y W (X ⊗ Z) ≫ (assocNat (𝟙 Y) (𝟙 W) (braid Z X)).hom) ▷ ((𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) := by
          rw [← blockBraidDressingMirror_left W Y Z X (braid Z Y), ← blockBraidDressingMirror_right Y W X Z (braid W X)]
    _ = 𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z) ≫ assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X)) ◁ (((assocInvNat (𝟙 W) (𝟙 Y) (braid Z X)).hom ≫ assocInv W Y (Z ⊗ X) ◁ (tensorIdLeft W Y (braid Z X)).hom) ▷ (assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X)) ◁ (((assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).inv ≫ (tensorIdRight (braid W Y) X Z).hom ▷ assocInv (Y ⊗ W) X Z) ▷ ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X)) ◁ ((braidInterchange W Z Y X).inv ▷ (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X))) ◁ ((pentVar₁Mirror W Y Z X).hom ▷ ((braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ assocInv W (Y ⊗ Z) X ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X)) ◁ ((pentVar₂Mirror Y W X Z).hom ▷ (((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        assoc W (Z ⊗ Y) X ◁ ((assocInvNat (𝟙 W) (braid Z Y) (𝟙 X)).hom ▷ ((assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ assocInv Y (W ⊗ X) Z ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ assocInv Y (W ⊗ X) Z ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z)) ◁ ((assocInvNat (𝟙 Y) (braid W X) (𝟙 Z)).inv ▷ assoc Y (X ⊗ W) Z) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) ◁ (assocCounit Y (X ⊗ W) Z).hom ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((assoc (W ⊗ Y) Z X ◁ (tensorIdRight (braid W Y) Z X).inv ≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).inv) ▷ ((𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X) ◁ (((tensorIdLeft Y W (braid Z X)).inv ▷ assoc Y W (X ⊗ Z) ≫ (assocNat (𝟙 Y) (𝟙 W) (braid Z X)).hom) ▷ ((𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)))) ⊗≫
        𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) :=
          (blockBraidDressingMirror_units_sorted_eq_windows X Y Z W).symm
    _ = 𝟙 (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ braid Z X)) ≫ assocInv W Y (X ⊗ Z) ≫ assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X)) ◁ (((assocInvNat (𝟙 W) (𝟙 Y) (braid Z X)).hom ≫ assocInv W Y (Z ⊗ X) ◁ (tensorIdLeft W Y (braid Z X)).hom) ▷ (assocInv (W ⊗ Y) X Z ≫ ((braid W Y ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Z) ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X) ≫ (𝟙 (W ⊗ Y) ⊗ₘ braid Z X)) ◁ (((assocInvNat (braid W Y) (𝟙 X) (𝟙 Z)).inv ≫ (tensorIdRight (braid W Y) X Z).hom ▷ assocInv (Y ⊗ W) X Z) ▷ ((assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Y Z X) ≫ assocInv W Y (Z ⊗ X)) ◁ ((braidInterchange W Z Y X).inv ▷ (assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X))) ◁ ((pentVar₁Mirror W Y Z X).hom ▷ ((braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assocInv (Y ⊗ W) X Z ≫ (assoc Y W X ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ ((braid Z Y) ⊗ₘ 𝟙 X)) ≫ assocInv W (Y ⊗ Z) X ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X)) ◁ ((pentVar₂Mirror Y W X Z).hom ▷ (((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        assoc W (Z ⊗ Y) X ◁ ((assocInvNat (𝟙 W) (braid Z Y) (𝟙 X)).hom ▷ ((assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ assocInv Y (W ⊗ X) Z ≫ ((𝟙 Y ⊗ₘ (braid W X)) ⊗ₘ 𝟙 Z) ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X ≫ ((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ assoc (W ⊗ Y) Z X ≫ (braid W Y ⊗ₘ 𝟙 (Z ⊗ X)) ≫ (𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z)) ◁ ((assocInvNat (𝟙 Y) (braid W X) (𝟙 Z)).inv ▷ assoc Y (X ⊗ W) Z) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X ≫ ((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X)) ◁ ((assoc (W ⊗ Y) Z X ◁ (tensorIdRight (braid W Y) Z X).inv ≫ (assocNat (braid W Y) (𝟙 Z) (𝟙 X)).inv) ▷ ((𝟙 (Y ⊗ W) ⊗ₘ braid Z X) ≫ assoc Y W (X ⊗ Z) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)) ≫ assocInv Y (X ⊗ W) Z ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X ≫ ((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X) ◁ (((tensorIdLeft Y W (braid Z X)).inv ▷ assoc Y W (X ⊗ Z) ≫ (assocNat (𝟙 Y) (𝟙 W) (braid Z X)).hom) ▷ ((𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)) ≫ assocInv Y (X ⊗ W) Z ≫ assoc Y (X ⊗ W) Z)) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z)) ≫ assocInv Y (X ⊗ W) Z ≫ assoc Y (X ⊗ W) Z) ⊗≫
        (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) ◁ (assocCounit Y (X ⊗ W) Z).hom ⊗≫
        𝟙 (((𝟙 W ⊗ₘ (braid Z Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Y Z ⊗ₘ 𝟙 X) ≫ ((braid W Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ assoc (Y ⊗ W) Z X ≫ assoc Y W (Z ⊗ X) ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ braid Z X)) ≫ (𝟙 Y ⊗ₘ assocInv W X Z) ≫ (𝟙 Y ⊗ₘ ((braid W X) ⊗ₘ 𝟙 Z))) :=
          (blockBraidDressingMirror_chain_eq_units_sorted X Y Z W).symm
    _ = _ := by
          bicategory

end BraidedMonoidalBicategory
end Cattrace
