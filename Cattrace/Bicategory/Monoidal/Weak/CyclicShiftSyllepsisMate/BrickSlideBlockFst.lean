import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# BRK-Y, block passer (first slot): a letter `f` slides past a two-strand block `Y₁ ⊗ Y₂` = it slides past `Y₁`, then past `Y₂`

Generic brick (G1 hand UA, 2026-12-02; node N-a of `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`, the N-regions of (u6):
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 4, §2 row N-a; `P0.md` §5). The twin of `braidNat_block_passes_snd_eq_strands`
(BrickSlideBlockSnd) for the hexagon `R`: the FIRST variable of its modification axiom, `hexagonR_naturality f (𝟙 Y₁) (𝟙 Y₂)`, solved for
the slide `braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)` of a letter `f : X ⟶ X'` in the FIRST slot of the braiding past the block `Y₁ ⊗ Y₂` in the second
slot. (The landed BRK-Y bricks of G1 hand LA, `braid_slide_whiskerLeft_eq_hexR` and `braid_slide_whiskerRight_eq_hexR`, are the same axiom at
`(𝟙, 𝟙, h)` and `(𝟙, g, 𝟙)`.) Between the two block openings `hexR X' Y₁ Y₂`, `hexR X Y₁ Y₂` it is the slide of `f` past the strand `Y₁`
under `− ⊗ Y₂` (`whiskerNatRight (braidNat f (𝟙 Y₁)) (𝟙 Y₂)`) followed by the slide of `f` past the strand `Y₂` under `Y₁ ⊗ −`
(`whiskerNatLeft (𝟙 Y₁) (braidNat f (𝟙 Y₂))`), with the three naturality squares of `a`. Used at `f` a crossing (`f = braid S' R`,
`braid R' R` in the N-regions of (u6)): each strand slide is then the first-slot Yang–Baxter cell inside `breenFramedIsoMirror`.

The unit constraint `𝟙 Y₁ ⊗ₘ 𝟙 Y₂ ≅ 𝟙 (Y₁ ⊗ Y₂)` is NOT in the statement: the slide is taken at the 1-cell `𝟙 Y₁ ⊗ₘ 𝟙 Y₂`, as the axiom
has it. Binder `[BraidedMonoidalBicategoryHexStructWeak B]`: only the hexagon `R` and its modification axiom.

Edge cases checked: `f = 𝟙 X` (both sides well typed, the two strand slides are trivial slides); `X`, `Y₁` or `Y₂` the unit object; the
statement is the axiom with the invertible cells moved across, so it holds in every model of the class. Search (2026-12-02):
`grep -rn "hexagonR_naturality" lean/Cattrace` — solved forms at `(𝟙, 𝟙, h)` and `(𝟙, g, 𝟙)` only (BrickSlideWhiskerLeft/Right and their
regions R1–R4), the generic `hexRVar₁_isModif` (BraidingNaturalityTensorFactor) is the variation, not the hexagon; the name: 0 hits.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **BRK-Y, block passer (first slot).** The slide of the letter `f : X ⟶ X'` past the block `Y₁ ⊗ Y₂` (`braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)`, framed
by the two `a` of the source word of the hexagon `R`) equals: the `a`-square at `(f, U_{Y₁}, U_{Y₂})` inverted, the block opening
`hexR X' Y₁ Y₂`, the slide of `f` past `Y₁` under `− ⊗ Y₂` (`whiskerNatRight`), the `a`-square at `(U_{Y₁}, f, U_{Y₂})`, the slide of `f` past
`Y₂` under `Y₁ ⊗ −` (`whiskerNatLeft`), the block opening `hexR X Y₁ Y₂` inverted, the `a`-square at `(U_{Y₁}, U_{Y₂}, f)` inverted.

**Source.** Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1122–1180: the hexagons are invertible MODIFICATIONS; the
modification axiom of `R` is the class field `BraidedMonoidalBicategoryHexStructWeak.hexagonR_naturality` (`Weak/Braided.lean` l. 183). The
solved form is the agents' (same shape as G1 hand LA's `braid_slide_whiskerLeft_eq_hexR`, the third variable of the same axiom).

**Proof (complete; LA's four regions R1–R4 of `braid_slide_whiskerLeft_eq_hexR`, BrickSlideWhiskerLeftR1–R4, with the variable in the first
slot; the same four steps as in BrickSlideRightStrand l. 30–160 for `S`).** Read the claim from right to left. (1) In the right-hand side
the three middle factors `whiskerNatRight (braidNat f (𝟙 Y₁)) (𝟙 Y₂)`, `assocNat (𝟙 Y₁) f (𝟙 Y₂)`, `whiskerNatLeft (𝟙 Y₁) (braidNat f (𝟙 Y₂))`,
each whiskered by the letters it does not touch, are by definition `(hexRTgtNat f (𝟙 Y₁) (𝟙 Y₂)).hom` (`hexRTgtNat`, `compNat` unfolded:
`simp only [hexRTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]`, then `bicategory` for the
associators of `B`); so the right-hand side is `(assocNat f (𝟙 Y₁) (𝟙 Y₂)).inv ▷ _ ⊗≫ (((f ⊗ₘ 𝟙 Y₁) ⊗ₘ 𝟙 Y₂) ◁ (hexR X' Y₁ Y₂).hom ≫
(hexRTgtNat f (𝟙 Y₁) (𝟙 Y₂)).hom) ⊗≫ (hexR X Y₁ Y₂).inv ▷ _ ⊗≫ _ ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv`. (2) By the axiom
`hexagonR_naturality f (𝟙 Y₁) (𝟙 Y₂)` the bracket is `(hexRSrcNat f (𝟙 Y₁) (𝟙 Y₂)).hom ≫ (hexR X Y₁ Y₂).hom ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f))`, and
`hexRSrcNat f (𝟙 Y₁) (𝟙 Y₂)` is by definition the pasting (`compNat`) of `assocNat f (𝟙 Y₁) (𝟙 Y₂)`, `braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)`,
`assocNat (𝟙 Y₁) (𝟙 Y₂) f` (unfold, `bicategory`). (3) The first square cancels its inverse in front (`Iso.inv_hom_id` after regrouping by
`bicategory`) and `(hexR X Y₁ Y₂).hom` cancels `(hexR X Y₁ Y₂).inv` (`Iso.hom_inv_id`). (4) The last square cancels its inverse
(`Iso.hom_inv_id`). What is left is the slide between the two `a`: the left-hand side. No other axiom. -/
theorem braidNat_block_passes_fst_eq_strands {X X' : B} (f : X ⟶ X') (Y₁ Y₂ : B) :
    (𝟙 _ ⊗≫
        assoc X Y₁ Y₂ ◁ ((braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)).hom ▷ assoc Y₁ Y₂ X') ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') =
    (𝟙 _ ⊗≫
        (assocNat f (𝟙 Y₁) (𝟙 Y₂)).inv ▷ (braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X') ⊗≫
        ((f ⊗ₘ 𝟙 Y₁) ⊗ₘ 𝟙 Y₂) ◁ (hexR X' Y₁ Y₂).hom ⊗≫
        (whiskerNatRight (braidNat f (𝟙 Y₁)) (𝟙 Y₂)).hom ▷ (assoc Y₁ X' Y₂ ≫ (𝟙 Y₁ ⊗ₘ braid X' Y₂)) ⊗≫
        (braid X Y₁ ⊗ₘ 𝟙 Y₂) ◁ ((assocNat (𝟙 Y₁) f (𝟙 Y₂)).hom ▷ (𝟙 Y₁ ⊗ₘ braid X' Y₂)) ⊗≫
        ((braid X Y₁ ⊗ₘ 𝟙 Y₂) ≫ assoc Y₁ X Y₂) ◁ (whiskerNatLeft (𝟙 Y₁) (braidNat f (𝟙 Y₂))).hom ⊗≫
        (hexR X Y₁ Y₂).inv ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f)) ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') := by
  symm
  -- (1) the three middle factors are `(hexRTgtNat f (𝟙 Y₁) (𝟙 Y₂)).hom`
  calc _ = (𝟙 _ ⊗≫
        (assocNat f (𝟙 Y₁) (𝟙 Y₂)).inv ▷ (braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X') ⊗≫
        (((f ⊗ₘ 𝟙 Y₁) ⊗ₘ 𝟙 Y₂) ◁ (hexR X' Y₁ Y₂).hom ≫ (hexRTgtNat f (𝟙 Y₁) (𝟙 Y₂)).hom) ⊗≫
        (hexR X Y₁ Y₂).inv ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f)) ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') := by
        simp only [hexRTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    -- (2) the modification axiom of the hexagon, then `hexRSrcNat` unfolded
    _ = (𝟙 _ ⊗≫
        (assocNat f (𝟙 Y₁) (𝟙 Y₂)).inv ▷ (braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X') ⊗≫
        ((hexRSrcNat f (𝟙 Y₁) (𝟙 Y₂)).hom ≫ (hexR X Y₁ Y₂).hom ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f))) ⊗≫
        (hexR X Y₁ Y₂).inv ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f)) ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') := by
        rw [BraidedMonoidalBicategoryHexStructWeak.hexagonR_naturality]
    _ = (𝟙 _ ⊗≫
        (assocNat f (𝟙 Y₁) (𝟙 Y₂)).inv ▷ (braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X') ⊗≫
        (assocNat f (𝟙 Y₁) (𝟙 Y₂)).hom ▷ (braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X') ⊗≫
        assoc X Y₁ Y₂ ◁ ((braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)).hom ▷ assoc Y₁ Y₂ X') ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).hom ⊗≫
        (hexR X Y₁ Y₂).hom ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f)) ⊗≫
        (hexR X Y₁ Y₂).inv ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f)) ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') := by
        simp only [hexRSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    -- (3) the first `a`-square and the hexagon cancel their inverses
    _ = (𝟙 _ ⊗≫
        ((assocNat f (𝟙 Y₁) (𝟙 Y₂)).inv ≫ (assocNat f (𝟙 Y₁) (𝟙 Y₂)).hom) ▷ (braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X') ⊗≫
        assoc X Y₁ Y₂ ◁ ((braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)).hom ▷ assoc Y₁ Y₂ X') ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).hom ⊗≫
        ((hexR X Y₁ Y₂).hom ≫ (hexR X Y₁ Y₂).inv) ▷ (𝟙 Y₁ ⊗ₘ (𝟙 Y₂ ⊗ₘ f)) ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') := by
        bicategory
    _ = (𝟙 _ ⊗≫
        assoc X Y₁ Y₂ ◁ ((braidNat f (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)).hom ▷ assoc Y₁ Y₂ X') ⊗≫
        (assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂)) ◁ ((assocNat (𝟙 Y₁) (𝟙 Y₂) f).hom ≫ (assocNat (𝟙 Y₁) (𝟙 Y₂) f).inv) ⊗≫
        𝟙 _ :
        assoc X Y₁ Y₂ ≫ (f ⊗ₘ (𝟙 Y₁ ⊗ₘ 𝟙 Y₂)) ≫ braid X' (Y₁ ⊗ Y₂) ≫ assoc Y₁ Y₂ X' ⟶
          assoc X Y₁ Y₂ ≫ braid X (Y₁ ⊗ Y₂) ≫ ((𝟙 Y₁ ⊗ₘ 𝟙 Y₂) ⊗ₘ f) ≫ assoc Y₁ Y₂ X') := by
        rw [Iso.inv_hom_id, Iso.hom_inv_id]
        bicategory
    -- (4) the last `a`-square cancels its inverse
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
