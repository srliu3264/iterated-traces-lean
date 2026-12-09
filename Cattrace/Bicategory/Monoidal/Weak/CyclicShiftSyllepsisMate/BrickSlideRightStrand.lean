import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-Y, right strand: the slide bricks for a strand passing from the RIGHT (`braid_slideR_whiskerRight_eq_hexS`, `braid_slideR_whiskerLeft_eq_hexS`)

Generic bricks (G1 hand BB, 2026-11-18; CS fit 19:30Z; generator `BB/cs/t20/gen_brick_rightstrand.py`), the letterwise mirrors of LA's
`braid_slide_whiskerLeft_eq_hexR`, `braid_slide_whiskerRight_eq_hexR` (BrickSlideWhiskerLeft/Right, regions R1–R4): LA's strand `S` slides from the LEFT
(`braidNat (𝟙 S) (…)`, block opening `hexR S X Y`); the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` slides its strands from the RIGHT
(`braidNat (…) (𝟙 S)`, block opening `hexS Y X S`), so its Stage 3 elementarisations (the mirrors of CR's Region6fT20a/b/e) need these twins. Proofs: LA's four
steps mirrored — fold `hexSTgtNat`, the modification axiom `hexagonS_naturality`, unfold `hexSSrcNat`, cancel the squares and the hexagon. Usable by the lower node too
(generic: any `BraidedMonoidalBicategoryHexStructWeak`).

* `braid_slideR_whiskerRight_eq_hexS (S X) {Y Y'} (h : Y ⟶ Y')`: `S` across `h ⊗ X` — the mirror of LA's whisker-LEFT brick (`S` across `X ⊗ h`);
* `braid_slideR_whiskerLeft_eq_hexS (S) {X X'} (g : X ⟶ X') (Z)`: `S` across `Z ⊗ g` — the mirror of LA's whisker-RIGHT brick (`S` across `g ⊗ Z`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- Step 1 of `braid_slideR_whiskerRight_eq_hexS`: the brick's right-hand side with `(hexSTgtNat …).hom` folded (`compNat` unfolded on the way; `bicategory` for the
`α` glue): the modification axiom's left-hand side appears between the first and the last two factors (the mirror of LA's `braid_slide_whiskerLeft_r1`). -/
theorem braid_slideR_whiskerRight_r1 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        (h ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) ◁ (hexS Y' X S).hom ⊗≫
        (whiskerNatLeft h (braidNat (𝟙 X) (𝟙 S))).hom ▷ (assocInv Y' S X ≫ (braid Y' S ⊗ₘ 𝟙 X)) ⊗≫
        (𝟙 Y ⊗ₘ braid X S) ◁ ((assocInvNat h (𝟙 S) (𝟙 X)).hom ▷ (braid Y' S ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 Y ⊗ₘ braid X S) ≫ assocInv Y S X) ◁ (whiskerNatRight (braidNat h (𝟙 S)) (𝟙 X)).hom ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) =
    (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        ((h ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) ◁ (hexS Y' X S).hom ≫ (hexSTgtNat h (𝟙 X) (𝟙 S)).hom) ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) := by
  simp only [hexSTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Step 2: the modification axiom of `S` (`hexagonS_naturality`), then `hexSSrcNat` unfolded (`compNat`; `bicategory` for the `α` glue). -/
theorem braid_slideR_whiskerRight_r2 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        ((h ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) ◁ (hexS Y' X S).hom ≫ (hexSTgtNat h (𝟙 X) (𝟙 S)).hom) ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) =
    (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).hom ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).hom ⊗≫
        (hexS Y X S).hom ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) := by
  calc _ = (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        ((hexSSrcNat h (𝟙 X) (𝟙 S)).hom ≫ (hexS Y X S).hom ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X)) ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) := by
        rw [BraidedMonoidalBicategoryHexStructWeak.hexagonS_naturality]
    _ = _ := by
        simp only [hexSSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- Step 3: the first `a•`-square and the hexagon cancel against their inverses (coherence regrouping, `Iso.inv_hom_id`, `Iso.hom_inv_id`). -/
theorem braid_slideR_whiskerRight_r3 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).hom ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).hom ⊗≫
        (hexS Y X S).hom ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) =
    (𝟙 _ ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ ((assocInvNat (𝟙 S) h (𝟙 X)).hom ≫ (assocInvNat (𝟙 S) h (𝟙 X)).inv) ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) := by
  calc _ = (𝟙 _ ⊗≫
        ((assocInvNat h (𝟙 X) (𝟙 S)).inv ≫ (assocInvNat h (𝟙 X) (𝟙 S)).hom) ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).hom ⊗≫
        ((hexS Y X S).hom ≫ (hexS Y X S).inv) ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, Iso.hom_inv_id]
        bicategory

/-- Step 4: the last `a•`-square cancels against its inverse. -/
theorem braid_slideR_whiskerRight_r4 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ ((assocInvNat (𝟙 S) h (𝟙 X)).hom ≫ (assocInvNat (𝟙 S) h (𝟙 X)).inv) ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) =
    (𝟙 _ ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) := by
  rw [Iso.hom_inv_id]
  bicategory

/-- **BRK-Y right strand (whiskerRight).** The slide of the RIGHT strand `S` across `h ⊗ X` (`h : Y ⟶ Y'`), framed by the two `a•`, equals: the `a•`-square inverted, the block
opening `hexS` of the braiding with the block, the far move (`whiskerNatLeft`/`whiskerNatRight` of the trivial slide), the `a•`-square, the bare slide of `S` across the
letter alone, the block opening `hexS` inverted, the `a•`-square inverted — the letterwise mirror of LA's `braid_slide_whiskerLeft_eq_hexR`
(the strand of LA's bricks slides from the left with `hexR`; the mirror node's strands slide from the right). -/
theorem braid_slideR_whiskerRight_eq_hexS (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        assocInv Y X S ◁ ((braidNat (h ⊗ₘ 𝟙 X) (𝟙 S)).hom ▷ assocInv S Y' X) ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) =
    (𝟙 _ ⊗≫
        (assocInvNat h (𝟙 X) (𝟙 S)).inv ▷ (braid (Y' ⊗ X) S ≫ assocInv S Y' X) ⊗≫
        (h ⊗ₘ (𝟙 X ⊗ₘ 𝟙 S)) ◁ (hexS Y' X S).hom ⊗≫
        (whiskerNatLeft h (braidNat (𝟙 X) (𝟙 S))).hom ▷ (assocInv Y' S X ≫ (braid Y' S ⊗ₘ 𝟙 X)) ⊗≫
        (𝟙 Y ⊗ₘ braid X S) ◁ ((assocInvNat h (𝟙 S) (𝟙 X)).hom ▷ (braid Y' S ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 Y ⊗ₘ braid X S) ≫ assocInv Y S X) ◁ (whiskerNatRight (braidNat h (𝟙 S)) (𝟙 X)).hom ⊗≫
        (hexS Y X S).inv ▷ ((𝟙 S ⊗ₘ h) ⊗ₘ 𝟙 X) ⊗≫
        (assocInv Y X S ≫ braid (Y ⊗ X) S) ◁ (assocInvNat (𝟙 S) h (𝟙 X)).inv ⊗≫
        𝟙 _ :
        assocInv Y X S ≫ ((h ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 S) ≫ braid (Y' ⊗ X) S ≫ assocInv S Y' X ⟶
          assocInv Y X S ≫ braid (Y ⊗ X) S ≫ (𝟙 S ⊗ₘ (h ⊗ₘ 𝟙 X)) ≫ assocInv S Y' X) :=
  (((braid_slideR_whiskerRight_r1 S X h).trans (braid_slideR_whiskerRight_r2 S X h)).trans
    ((braid_slideR_whiskerRight_r3 S X h).trans (braid_slideR_whiskerRight_r4 S X h))).symm

/-- Step 1 of `braid_slideR_whiskerLeft_eq_hexS`: the brick's right-hand side with `(hexSTgtNat …).hom` folded (`compNat` unfolded on the way; `bicategory` for the
`α` glue): the modification axiom's left-hand side appears between the first and the last two factors (the mirror of LA's `braid_slide_whiskerRight_r1`). -/
theorem braid_slideR_whiskerLeft_r1 (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        (𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 S)) ◁ (hexS Z X' S).hom ⊗≫
        (whiskerNatLeft (𝟙 Z) (braidNat g (𝟙 S))).hom ▷ (assocInv Z S X' ≫ (braid Z S ⊗ₘ 𝟙 X')) ⊗≫
        (𝟙 Z ⊗ₘ braid X S) ◁ ((assocInvNat (𝟙 Z) (𝟙 S) g).hom ▷ (braid Z S ⊗ₘ 𝟙 X')) ⊗≫
        ((𝟙 Z ⊗ₘ braid X S) ≫ assocInv Z S X) ◁ (whiskerNatRight (braidNat (𝟙 Z) (𝟙 S)) g).hom ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') =
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        ((𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 S)) ◁ (hexS Z X' S).hom ≫ (hexSTgtNat (𝟙 Z) g (𝟙 S)).hom) ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') := by
  simp only [hexSTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Step 2: the modification axiom of `S` (`hexagonS_naturality`), then `hexSSrcNat` unfolded (`compNat`; `bicategory` for the `α` glue). -/
theorem braid_slideR_whiskerLeft_r2 (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        ((𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 S)) ◁ (hexS Z X' S).hom ≫ (hexSTgtNat (𝟙 Z) g (𝟙 S)).hom) ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') =
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).hom ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).hom ⊗≫
        (hexS Z X S).hom ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') := by
  calc _ = (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        ((hexSSrcNat (𝟙 Z) g (𝟙 S)).hom ≫ (hexS Z X S).hom ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g)) ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') := by
        rw [BraidedMonoidalBicategoryHexStructWeak.hexagonS_naturality]
    _ = _ := by
        simp only [hexSSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

/-- Step 3: the first `a•`-square and the hexagon cancel against their inverses (coherence regrouping, `Iso.inv_hom_id`, `Iso.hom_inv_id`). -/
theorem braid_slideR_whiskerLeft_r3 (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).hom ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).hom ⊗≫
        (hexS Z X S).hom ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') =
    (𝟙 _ ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ ((assocInvNat (𝟙 S) (𝟙 Z) g).hom ≫ (assocInvNat (𝟙 S) (𝟙 Z) g).inv) ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') := by
  calc _ = (𝟙 _ ⊗≫
        ((assocInvNat (𝟙 Z) g (𝟙 S)).inv ≫ (assocInvNat (𝟙 Z) g (𝟙 S)).hom) ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).hom ⊗≫
        ((hexS Z X S).hom ≫ (hexS Z X S).inv) ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, Iso.hom_inv_id]
        bicategory

/-- Step 4: the last `a•`-square cancels against its inverse. -/
theorem braid_slideR_whiskerLeft_r4 (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ ((assocInvNat (𝟙 S) (𝟙 Z) g).hom ≫ (assocInvNat (𝟙 S) (𝟙 Z) g).inv) ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') =
    (𝟙 _ ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') := by
  rw [Iso.hom_inv_id]
  bicategory

/-- **BRK-Y right strand (whiskerLeft).** The slide of the RIGHT strand `S` across `Z ⊗ g` (`g : X ⟶ X'`), framed by the two `a•`, equals: the `a•`-square inverted, the block
opening `hexS` of the braiding with the block, the far move (`whiskerNatLeft`/`whiskerNatRight` of the trivial slide), the `a•`-square, the bare slide of `S` across the
letter alone, the block opening `hexS` inverted, the `a•`-square inverted — the letterwise mirror of LA's `braid_slide_whiskerRight_eq_hexR`
(the strand of LA's bricks slides from the left with `hexR`; the mirror node's strands slide from the right). -/
theorem braid_slideR_whiskerLeft_eq_hexS (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        assocInv Z X S ◁ ((braidNat (𝟙 Z ⊗ₘ g) (𝟙 S)).hom ▷ assocInv S Z X') ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') =
    (𝟙 _ ⊗≫
        (assocInvNat (𝟙 Z) g (𝟙 S)).inv ▷ (braid (Z ⊗ X') S ≫ assocInv S Z X') ⊗≫
        (𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 S)) ◁ (hexS Z X' S).hom ⊗≫
        (whiskerNatLeft (𝟙 Z) (braidNat g (𝟙 S))).hom ▷ (assocInv Z S X' ≫ (braid Z S ⊗ₘ 𝟙 X')) ⊗≫
        (𝟙 Z ⊗ₘ braid X S) ◁ ((assocInvNat (𝟙 Z) (𝟙 S) g).hom ▷ (braid Z S ⊗ₘ 𝟙 X')) ⊗≫
        ((𝟙 Z ⊗ₘ braid X S) ≫ assocInv Z S X) ◁ (whiskerNatRight (braidNat (𝟙 Z) (𝟙 S)) g).hom ⊗≫
        (hexS Z X S).inv ▷ ((𝟙 S ⊗ₘ 𝟙 Z) ⊗ₘ g) ⊗≫
        (assocInv Z X S ≫ braid (Z ⊗ X) S) ◁ (assocInvNat (𝟙 S) (𝟙 Z) g).inv ⊗≫
        𝟙 _ :
        assocInv Z X S ≫ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 S) ≫ braid (Z ⊗ X') S ≫ assocInv S Z X' ⟶
          assocInv Z X S ≫ braid (Z ⊗ X) S ≫ (𝟙 S ⊗ₘ (𝟙 Z ⊗ₘ g)) ≫ assocInv S Z X') :=
  (((braid_slideR_whiskerLeft_r1 S g Z).trans (braid_slideR_whiskerLeft_r2 S g Z)).trans
    ((braid_slideR_whiskerLeft_r3 S g Z).trans (braid_slideR_whiskerLeft_r4 S g Z))).symm

end BraidedMonoidalBicategory
end Cattrace
