import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerLeftR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerLeftR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerLeftR3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideWhiskerLeftR4

/-!
# BRK-Y (left): a strand slides across a left-whiskered letter `U_X ⊗ h` = through the block `X ⊗ −` (the modification axiom of `R` at `(U_S, U_X, h)`)

Brick for Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-11-18, DESIGN57.md §7.6.R2 (II.5), §7.6.R3 "BRK-Y, 2 statements";
CS's design, Route B). CS: FITS (12:4xZ). PROOF: the four regions 1–4 (standalone modules), chained.

In the M-path the strand `S` slides across the letters `R' ⊗ b_{R,S'}` and `S' ⊗ a` — 1-cells `U_X ⊗ h` with `h` a crossing or an associator of the
other strands. This brick writes the slide `braidNat (𝟙 S) (𝟙 X ⊗ₘ h)` (whiskered by the associators `a_{S,X,Y}`, `a_{X,Y',S}` of the hexagon source word)
as: the block opening `hexR S X Y'` of `b_{S,X⊗Y'}` into `b_{S,X}`, `b_{S,Y'}`, the slide of `S` across `h` ALONE under `U_X ⊗ −` (`braidNat (𝟙 S) h`:
for `h = b_{Y,Z}` this is the Yang–Baxter `braidNatSndViaBreen` by `braidNat_snd_eq_viaBreen`), the closing `hexR S X Y`⁻¹, with the naturality
squares of `a` at `(U_S, U_X, h)`, `(U_X, U_S, h)`, `(U_X, h, U_S)` and the whiskered trivial slide `whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) h` (the braiding's
naturality at identities, dressed by the unit constraints — the "unit dressing"). It is the modification axiom of the hexagon `R`,
`BraidedMonoidalBicategoryHexStructWeak.hexagonR_naturality (𝟙 S) (𝟙 X) h` (Weak/Braided.lean), with `hexRSrcNat`/`hexRTgtNat` unfolded
(`compNat`, three `α`-glue) and solved for the slide. Generic in `h : Y ⟶ Y'`. Binder `[BraidedMonoidalBicategoryHexStructWeak B]`.
Proof route: `hexagonR_naturality (𝟙 S) (𝟙 X) h`; `simp only [hexRSrcNat, hexRTgtNat, compNat, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
Iso.symm_hom]`; cancel `(assocNat (𝟙 S) (𝟙 X) h)` and `(assocNat (𝟙 X) h (𝟙 S))` on the two sides (`Iso.hom_inv_id`); `bicategory` for the glue.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **BRK-Y (left).** The slide of `S` across `U_X ⊗ h` equals: the `a`-square at `(U_S, U_X, h)` inverted, the block opening `hexR S X Y'`, the trivial slide
of `S` across `U_X` whiskered by `h` (`whiskerNatRight`), the `a`-square at `(U_X, U_S, h)`, the slide of `S` across `h` under `U_X ⊗ −` (`whiskerNatLeft`),
the block opening `hexR S X Y` inverted, the `a`-square at `(U_X, h, U_S)` inverted. Statement only. -/
theorem braid_slide_whiskerLeft_eq_hexR (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        assoc S X Y ◁ ((braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom ▷ assoc X Y' S) ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) =
    (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        ((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ h) ◁ (hexR S X Y').hom ⊗≫
        (whiskerNatRight (braidNat (𝟙 S) (𝟙 X)) h).hom ▷ (assoc X S Y' ≫ (𝟙 X ⊗ₘ braid S Y')) ⊗≫
        (braid S X ⊗ₘ 𝟙 Y) ◁ ((assocNat (𝟙 X) (𝟙 S) h).hom ▷ (𝟙 X ⊗ₘ braid S Y')) ⊗≫
        ((braid S X ⊗ₘ 𝟙 Y) ≫ assoc X S Y) ◁ (whiskerNatLeft (𝟙 X) (braidNat (𝟙 S) h)).hom ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
  exact (((braid_slide_whiskerLeft_r1 S X h).trans (braid_slide_whiskerLeft_r2 S X h)).trans ((braid_slide_whiskerLeft_r3 S X h).trans (braid_slide_whiskerLeft_r4 S X h))).symm

end BraidedMonoidalBicategory
end Cattrace
