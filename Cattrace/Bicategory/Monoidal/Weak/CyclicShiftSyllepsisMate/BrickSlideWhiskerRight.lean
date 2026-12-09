import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerRightR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerRightR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerRightR3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerRightR4

/-!
# BRK-Y (right): a strand slides across a right-whiskered letter `g ⊗ U_Z` = through the block `− ⊗ Z` (the modification axiom of `R` at `(U_S, g, U_Z)`)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18, DESIGN57.md §7.6.R2 (II.5), §7.6.R3 "BRK-Y, 2 statements";
CS's design, Route B). CS: FITS (12:4xZ). PROOF: the four regions 1–4 (standalone modules), chained. The twin of BrickSlideWhiskerLeft for the letters `b_{R',S'} ⊗ R`,
`a• ⊗ …` of the M-path: the slide `braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)` as the block opening `hexR S X' Z`, the slide of `S` across `g` alone (`whiskerNatRight
(braidNat (𝟙 S) g) (𝟙 Z)`; for `g = b_{X,Y}` the Yang–Baxter by `braidNat_snd_eq_viaBreen`), the trivial slide across `U_Z` under `g ⊗ −`
(`whiskerNatLeft g (braidNat (𝟙 S) (𝟙 Z))`, unit dressing), the closing `hexR S X Z`⁻¹ and the three `a`-squares — the modification axiom
`hexagonR_naturality (𝟙 S) g (𝟙 Z)` unfolded and solved for the slide. Generic in `g : X ⟶ X'`. Binder `[BraidedMonoidalBicategoryHexStructWeak B]`.
Proof route as the left twin's.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **BRK-Y (right).** The slide of `S` across `g ⊗ U_Z` equals: the `a`-square at `(U_S, g, U_Z)` inverted, the block opening `hexR S X' Z`, the slide of `S`
across `g` whiskered by `U_Z` (`whiskerNatRight`), the `a`-square at `(g, U_S, U_Z)`, the trivial slide of `S` across `U_Z` under `g ⊗ −` (`whiskerNatLeft`),
the block opening `hexR S X Z` inverted, the `a`-square at `(g, U_Z, U_S)` inverted. Statement only. -/
theorem braid_slide_whiskerRight_eq_hexR (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        assoc S X Z ◁ ((braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom ▷ assoc X' Z S) ⊗≫
        𝟙 _ :
        assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ⟶
          assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) =
    (𝟙 _ ⊗≫
        (assocNat (𝟙 S) g (𝟙 Z)).inv ▷ (braid S (X' ⊗ Z) ≫ assoc X' Z S) ⊗≫
        ((𝟙 S ⊗ₘ g) ⊗ₘ 𝟙 Z) ◁ (hexR S X' Z).hom ⊗≫
        (whiskerNatRight (braidNat (𝟙 S) g) (𝟙 Z)).hom ▷ (assoc X' S Z ≫ (𝟙 X' ⊗ₘ braid S Z)) ⊗≫
        (braid S X ⊗ₘ 𝟙 Z) ◁ ((assocNat g (𝟙 S) (𝟙 Z)).hom ▷ (𝟙 X' ⊗ₘ braid S Z)) ⊗≫
        ((braid S X ⊗ₘ 𝟙 Z) ≫ assoc X S Z) ◁ (whiskerNatLeft g (braidNat (𝟙 S) (𝟙 Z))).hom ⊗≫
        (hexR S X Z).inv ▷ (g ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ (assocNat g (𝟙 Z) (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ⟶
          assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) := by
  exact (((braid_slide_whiskerRight_r1 S g Z).trans (braid_slide_whiskerRight_r2 S g Z)).trans ((braid_slide_whiskerRight_r3 S g Z).trans (braid_slide_whiskerRight_r4 S g Z))).symm

end BraidedMonoidalBicategory
end Cattrace
