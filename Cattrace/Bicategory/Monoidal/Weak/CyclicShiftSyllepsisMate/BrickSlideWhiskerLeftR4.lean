import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-Y (left), region 4: `braid_slide_whiskerLeft_r4`

Proof region of the brick (G1 hand LA, 2026-11-18; Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat`, DESIGN57.md §7.6.R2 (II.5)). The last pair `assocNat assocNat⁻¹` (third slot) cancels: the slide alone remains.
Standalone (both sides explicit chains of landed cells); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The last pair `assocNat assocNat⁻¹` (third slot) cancels: the slide alone remains. -/
theorem braid_slide_whiskerLeft_r4 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        assoc S X Y ◁ ((braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom ▷ assoc X Y' S) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ ((assocNat (𝟙 X) h (𝟙 S)).hom ≫ (assocNat (𝟙 X) h (𝟙 S)).inv) ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) =
    (𝟙 _ ⊗≫
        assoc S X Y ◁ ((braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom ▷ assoc X Y' S) ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
  calc _ = (𝟙 _ ⊗≫
        assoc S X Y ◁ ((braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom ▷ assoc X Y' S) ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
        rw [Iso.hom_inv_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
