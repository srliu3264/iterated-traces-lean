import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocR1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocR1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocR3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideAssocR4

/-!
# BRK-A: a strand slides across an associator = the two block openings (Stay's axiom (1,3) read at the letters)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18, DESIGN57.md §7.6.R2 (I.2), §7.6.R3; CS's design,
Route B). CS: FITS (12:4xZ). PROOF: the five regions R1a, R1b, R2, R3, R4 (standalone modules), chained.

In the M-path the strand `S` slides across associators of the other three strands: the naturality 2-cell `braidNat (𝟙 S) (assoc X Y Z)` of the
braiding at `(U_S, a_{X,Y,Z})`. This brick writes that slide (in the whiskered position in which it occurs in Stay's equation (1,3) — the class
axiom `BraidedMonoidalBicategoryWeak.shuffle_1_3 X Y Z W`, Weak/Braided.lean, the strand `X` sliding across `a_{Y,Z,W}`) as the composite of
the OTHER eleven faces of that equation: the block openings `hexR X (Y ⊗ Z) W` and `hexR X Y (Z ⊗ W)` (R1, L4⁻¹), the single-strand hexagons
`hexR X Y Z ⊗ U_W` (`tensorRightIso₃₃`) and `U_Y ⊗ hexR X Z W` (`tensorLeftIso₃₃`) (R4, R6), the pentagonators `π_{Y,Z,W,X}`, `π_{Y,Z,X,W}`,
`π_{Y,X,Z,W}`, `π_{X,Y,Z,W}` (L1⁻¹, R3, L6⁻¹, L3⁻¹) and the naturality squares of `a` with their unit constraints (R2, R5, L5⁻¹). Letters:
`X Y Z W` as in the axiom (`X` = the sliding strand). Proof route: `h := shuffle_1_3 X Y Z W`; the left-hand side of `h` is
`L1 ⊗≫ L2 ⊗≫ L3 ⊗≫ L4 ⊗≫ L5 ⊗≫ L6` with `L2` the slide; compose `h` with `L1⁻¹` in front and `L6⁻¹ L5⁻¹ L4⁻¹ L3⁻¹` behind and cancel the
`hom/inv` pairs (`Iso.hom_inv_id`, `Iso.inv_hom_id`, `bicategory` for the `⊗≫` glue) — the whisker contexts of the factors are the axiom's.
Binder `[BraidedMonoidalBicategoryWeak B]` (the axiom's class); no sylleptic structure is used. The six slides of the M-path and the mirror's are
instances (for `braidNat (𝟙 S) (assocInv …)` the slide at the inverse 1-cell: by the mate of this brick or its `assocInv` twin, to be added if P0 needs it).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **BRK-A.** The slide of the strand `X` across `a_{Y,Z,W}` (the face L2 of Stay's equation (1,3), in its whiskered position) equals the composite
of the equation's other eleven faces: `π_{Y,Z,W,X}`, the block opening `hexR X (Y⊗Z) W`, the `a`-square at `(U_Y, U_Z, b_{X,W})`, `π⁻¹_{Y,Z,X,W}`,
`hexR X Y Z ⊗ U_W`, the `a`-square at `(U_Y, b_{X,Z}, U_W)`, `(U_Y ⊗ hexR X Z W)⁻¹`, `π_{Y,X,Z,W}`, the `a`-square at `(b_{X,Y}, U_Z, U_W)` with its unit
constraint, the block opening `hexR X Y (Z⊗W)` inverted, `π⁻¹_{X,Y,Z,W}`. Statement only. -/
theorem braid_slide_assoc_eq_blocks (X Y Z W : B) :
    (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
    (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).hom ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR X (Y ⊗ Z) W).hom ▷ assoc Y Z (W ⊗ X)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ assoc (Y ⊗ Z) X W ◁ ((tensorIdLeft Y Z (braid X W)).inv ▷ assoc Y Z (W ⊗ X) ≫ (assocNat (𝟙 Y) (𝟙 Z) (braid X W)).hom) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y Z X W).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
        (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷ (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).hom ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁ (tensorLeftIso₃₃ Y (hexR X Z W)).inv ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).hom) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
  exact ((((braid_slide_assoc_r1a X Y Z W).trans (braid_slide_assoc_r1b X Y Z W)).trans (braid_slide_assoc_r2 X Y Z W)).trans
    ((braid_slide_assoc_r3 X Y Z W).trans (braid_slide_assoc_r4 X Y Z W))).symm

end BraidedMonoidalBicategory
end Cattrace
