import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-Y (left), region 1: `braid_slide_whiskerLeft_r1`

Proof region of the brick (G1 hand LA, 2026-11-18; Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat`, DESIGN57.md §7.6.R2 (II.5)). The brick's right-hand side with `(hexRTgtNat (𝟙 S) …).hom` folded (`compNat` unfolded on the way; `bicategory` for the `α` glue): the modification axiom's left-hand side appears between the first and the last two factors.
Standalone (both sides explicit chains of landed cells); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The brick's right-hand side with `(hexRTgtNat (𝟙 S) …).hom` folded (`compNat` unfolded on the way; `bicategory` for the `α` glue): the modification axiom's left-hand side appears between the first and the last two factors. -/
theorem braid_slide_whiskerLeft_r1 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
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
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) =
    (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        (((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ h) ◁ (hexR S X Y').hom ≫ (hexRTgtNat (𝟙 S) (𝟙 X) h).hom) ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
  calc _ = (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        (((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ h) ◁ (hexR S X Y').hom ≫ (hexRTgtNat (𝟙 S) (𝟙 X) h).hom) ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
        simp only [hexRTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
