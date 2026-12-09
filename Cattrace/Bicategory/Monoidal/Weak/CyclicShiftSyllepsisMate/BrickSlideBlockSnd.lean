import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# BRK-Y, block passer (second slot): a letter `h` slides past a two-strand block `X₁ ⊗ X₂` = it slides past `X₂`, then past `X₁`

Generic brick (G1 hand UA, 2026-12-02; node N-a of `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`, the N-regions of (u6):
`lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 4, §2 row N-a; `P0.md` §5). The landed slide bricks BRK-Y solve the modification
axioms of the hexagons for the slide of ONE strand past a whiskered letter: `hexagonR_naturality` at `(𝟙, 𝟙, h)`, `(𝟙, g, 𝟙)`
(`braid_slide_whiskerLeft_eq_hexR`, `braid_slide_whiskerRight_eq_hexR`, G1 hand LA) and `hexagonS_naturality` at `(h, 𝟙, 𝟙)`, `(𝟙, g, 𝟙)`
(`braid_slideR_whiskerRight_eq_hexS`, `braid_slideR_whiskerLeft_eq_hexS`, G1 hand BB). This brick is the THIRD variable of the axiom of `S`:
`hexagonS_naturality (𝟙 X₁) (𝟙 X₂) h`, solved for the slide `braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h` of a letter `h : Z ⟶ Z'` in the SECOND slot of the
braiding past the block `X₁ ⊗ X₂` in the first slot. Between the two block openings `hexS X₁ X₂ Z'`, `hexS X₁ X₂ Z` it is the slide of `h`
past the strand `X₂` under `X₁ ⊗ −` (`whiskerNatLeft (𝟙 X₁) (braidNat (𝟙 X₂) h)`) followed by the slide of `h` past the strand `X₁` under
`− ⊗ X₂` (`whiskerNatRight (braidNat (𝟙 X₁) h) (𝟙 X₂)`), with the three naturality squares of `a•`. Used at `h` a crossing
(`h = braid R' S`, `braid S' S` in the N-regions of (u6)): each strand slide is then a Yang–Baxter cell by `braidNat_snd_eq_viaBreen`.

The unit constraint `𝟙 X₁ ⊗ₘ 𝟙 X₂ ≅ 𝟙 (X₁ ⊗ X₂)` is NOT in the statement: the slide is taken at the 1-cell `𝟙 X₁ ⊗ₘ 𝟙 X₂`, as the axiom
has it (the passage to `braidNat (𝟙 (X₁ ⊗ X₂)) h` is `braidNat_natural` at `tensorIdLeft`/`tensorIdRight`, done where it is used).
Binder `[BraidedMonoidalBicategoryHexStructWeak B]`: only the hexagon `S` and its modification axiom.

Edge cases checked: `h = 𝟙 Z` (both sides well typed, the two strand slides are trivial slides); `X₁`, `X₂` or `Z` the unit object (no unit
constraint of `⊗` at the unit object enters); the statement is the axiom with the invertible cells moved across, so it holds in every model
of the class. Search (2026-12-02): `grep -rn "hexagonS_naturality" lean/Cattrace` — solved forms at `(h, 𝟙, 𝟙)` and `(𝟙, g, 𝟙)` only
(BrickSlideRightStrand), the generic `hexSVar₁_isModif` (BraidingNaturalityTensorFactor) is the variation, not the hexagon; the name: 0 hits.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **BRK-Y, block passer (second slot).** The slide of the letter `h : Z ⟶ Z'` past the block `X₁ ⊗ X₂` (`braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h`, framed
by the two `a•` of the source word of the hexagon `S`) equals: the `a•`-square at `(U_{X₁}, U_{X₂}, h)` inverted, the block opening
`hexS X₁ X₂ Z'`, the slide of `h` past `X₂` under `X₁ ⊗ −` (`whiskerNatLeft`), the `a•`-square at `(U_{X₁}, h, U_{X₂})`, the slide of `h` past
`X₁` under `− ⊗ X₂` (`whiskerNatRight`), the block opening `hexS X₁ X₂ Z` inverted, the `a•`-square at `(h, U_{X₁}, U_{X₂})` inverted.

**Source.** Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1122–1180: the hexagons are invertible MODIFICATIONS; the
modification axiom of `S` is the class field `BraidedMonoidalBicategoryHexStructWeak.hexagonS_naturality` (`Weak/Braided.lean` l. 190). The
solved form is the agents' (same shape as G1 hand BB's `braid_slideR_whiskerRight_eq_hexS`, the first variable of the same axiom).

**Proof (complete; BB's four steps of `braid_slideR_whiskerRight_eq_hexS`, BrickSlideRightStrand l. 30–160, with the variable in the third
slot).** Read the claim from right to left. (1) In the right-hand side the three middle factors `whiskerNatLeft (𝟙 X₁) (braidNat (𝟙 X₂) h)`,
`assocInvNat (𝟙 X₁) h (𝟙 X₂)`, `whiskerNatRight (braidNat (𝟙 X₁) h) (𝟙 X₂)`, each whiskered by the letters it does not touch, are by
definition `(hexSTgtNat (𝟙 X₁) (𝟙 X₂) h).hom` (`hexSTgtNat`, `compNat` unfolded: `simp only [hexSTgtNat, compNat, Iso.trans_hom, Iso.symm_hom,
whiskerLeftIso_hom, whiskerRightIso_hom]`, then `bicategory` for the associators of `B`); so the right-hand side is
`(assocInvNat (𝟙 X₁) (𝟙 X₂) h).inv ▷ _ ⊗≫ ((𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ h)) ◁ (hexS X₁ X₂ Z').hom ≫ (hexSTgtNat (𝟙 X₁) (𝟙 X₂) h).hom) ⊗≫
(hexS X₁ X₂ Z).inv ▷ _ ⊗≫ _ ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv`. (2) By the axiom `hexagonS_naturality (𝟙 X₁) (𝟙 X₂) h` the bracket is
`(hexSSrcNat (𝟙 X₁) (𝟙 X₂) h).hom ≫ (hexS X₁ X₂ Z).hom ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂)`, and `hexSSrcNat (𝟙 X₁) (𝟙 X₂) h` is by definition the
pasting (`compNat`) of `assocInvNat (𝟙 X₁) (𝟙 X₂) h`, `braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h`, `assocInvNat h (𝟙 X₁) (𝟙 X₂)` (unfold, `bicategory`). (3) The
first square cancels its inverse in front (`Iso.inv_hom_id` after regrouping by `bicategory`) and `(hexS X₁ X₂ Z).hom` cancels
`(hexS X₁ X₂ Z).inv` (`Iso.hom_inv_id`). (4) The last square cancels its inverse (`Iso.hom_inv_id`). What is left is the slide between the two
`a•`: the left-hand side. No other axiom. -/
theorem braidNat_block_passes_snd_eq_strands (X₁ X₂ : B) {Z Z' : B} (h : Z ⟶ Z') :
    (𝟙 _ ⊗≫
        assocInv X₁ X₂ Z ◁ ((braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h).hom ▷ assocInv Z' X₁ X₂) ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) =
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 X₁) (𝟙 X₂) h).inv ▷ (braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂) ⊗≫
        (𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ h)) ◁ (hexS X₁ X₂ Z').hom ⊗≫
        (whiskerNatLeft (𝟙 X₁) (braidNat (𝟙 X₂) h)).hom ▷ (assocInv X₁ Z' X₂ ≫ (braid X₁ Z' ⊗ₘ 𝟙 X₂)) ⊗≫
        (𝟙 X₁ ⊗ₘ braid X₂ Z) ◁ ((assocInvNat (𝟙 X₁) h (𝟙 X₂)).hom ▷ (braid X₁ Z' ⊗ₘ 𝟙 X₂)) ⊗≫
        ((𝟙 X₁ ⊗ₘ braid X₂ Z) ≫ assocInv X₁ Z X₂) ◁ (whiskerNatRight (braidNat (𝟙 X₁) h) (𝟙 X₂)).hom ⊗≫
        (hexS X₁ X₂ Z).inv ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) := by
  symm
  -- (1) the three middle factors are `(hexSTgtNat (𝟙 X₁) (𝟙 X₂) h).hom`
  calc _ = (𝟙 _ ⊗≫
        (assocInvNat (𝟙 X₁) (𝟙 X₂) h).inv ▷ (braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂) ⊗≫
        ((𝟙 X₁ ⊗ₘ (𝟙 X₂ ⊗ₘ h)) ◁ (hexS X₁ X₂ Z').hom ≫ (hexSTgtNat (𝟙 X₁) (𝟙 X₂) h).hom) ⊗≫
        (hexS X₁ X₂ Z).inv ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) := by
        simp only [hexSTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    -- (2) the modification axiom of the hexagon, then `hexSSrcNat` unfolded
    _ = (𝟙 _ ⊗≫
        (assocInvNat (𝟙 X₁) (𝟙 X₂) h).inv ▷ (braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂) ⊗≫
        ((hexSSrcNat (𝟙 X₁) (𝟙 X₂) h).hom ≫ (hexS X₁ X₂ Z).hom ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂)) ⊗≫
        (hexS X₁ X₂ Z).inv ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) := by
        rw [BraidedMonoidalBicategoryHexStructWeak.hexagonS_naturality]
    _ = (𝟙 _ ⊗≫
        (assocInvNat (𝟙 X₁) (𝟙 X₂) h).inv ▷ (braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂) ⊗≫
        (assocInvNat (𝟙 X₁) (𝟙 X₂) h).hom ▷ (braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂) ⊗≫
        assocInv X₁ X₂ Z ◁ ((braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h).hom ▷ assocInv Z' X₁ X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).hom ⊗≫
        (hexS X₁ X₂ Z).hom ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂) ⊗≫
        (hexS X₁ X₂ Z).inv ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) := by
        simp only [hexSSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    -- (3) the first `a•`-square and the hexagon cancel their inverses
    _ = (𝟙 _ ⊗≫
        ((assocInvNat (𝟙 X₁) (𝟙 X₂) h).inv ≫ (assocInvNat (𝟙 X₁) (𝟙 X₂) h).hom) ▷ (braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂) ⊗≫
        assocInv X₁ X₂ Z ◁ ((braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h).hom ▷ assocInv Z' X₁ X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).hom ⊗≫
        ((hexS X₁ X₂ Z).hom ≫ (hexS X₁ X₂ Z).inv) ▷ ((h ⊗ₘ 𝟙 X₁) ⊗ₘ 𝟙 X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) := by
        bicategory
    _ = (𝟙 _ ⊗≫
        assocInv X₁ X₂ Z ◁ ((braidNat (𝟙 X₁ ⊗ₘ 𝟙 X₂) h).hom ▷ assocInv Z' X₁ X₂) ⊗≫
        (assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z) ◁ ((assocInvNat h (𝟙 X₁) (𝟙 X₂)).hom ≫ (assocInvNat h (𝟙 X₁) (𝟙 X₂)).inv) ⊗≫
        𝟙 _ :
        assocInv X₁ X₂ Z ≫ ((𝟙 X₁ ⊗ₘ 𝟙 X₂) ⊗ₘ h) ≫ braid (X₁ ⊗ X₂) Z' ≫ assocInv Z' X₁ X₂ ⟶
          assocInv X₁ X₂ Z ≫ braid (X₁ ⊗ X₂) Z ≫ (h ⊗ₘ (𝟙 X₁ ⊗ₘ 𝟙 X₂)) ≫ assocInv Z' X₁ X₂) := by
        rw [Iso.inv_hom_id, Iso.hom_inv_id]
        bicategory
    -- (4) the last `a•`-square cancels its inverse
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
