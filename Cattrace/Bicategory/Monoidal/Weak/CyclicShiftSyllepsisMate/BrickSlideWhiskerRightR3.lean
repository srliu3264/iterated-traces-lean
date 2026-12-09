import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-Y (right), region 3: `braid_slide_whiskerRight_r3`

Proof region of the brick (G1 hand LA, 2026-11-18; Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat`, DESIGN57.md §7.6.R2 (II.5)). The pairs `assocNat⁻¹ assocNat` (first slot) and `hexR hexR⁻¹` cancel (`Iso.inv_hom_id`, `Iso.hom_inv_id`).
Standalone (both sides explicit chains of landed cells); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The pairs `assocNat⁻¹ assocNat` (first slot) and `hexR hexR⁻¹` cancel (`Iso.inv_hom_id`, `Iso.hom_inv_id`). -/
theorem braid_slide_whiskerRight_r3 (S : B) {X X' : B} (g : X ⟶ X') (Z : B) :
    (𝟙 _ ⊗≫
        (assocNat (𝟙 S) g (𝟙 Z)).inv ▷ (braid S (X' ⊗ Z) ≫ assoc X' Z S) ⊗≫
        (assocNat (𝟙 S) g (𝟙 Z)).hom ▷ (braid S (X' ⊗ Z) ≫ assoc X' Z S) ⊗≫
        assoc S X Z ◁ ((braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom ▷ assoc X' Z S) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ (assocNat g (𝟙 Z) (𝟙 S)).hom ⊗≫
        (hexR S X Z).hom ▷ (g ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ⊗≫
        (hexR S X Z).inv ▷ (g ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ (assocNat g (𝟙 Z) (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ⟶
          assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) =
    (𝟙 _ ⊗≫
        assoc S X Z ◁ ((braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom ▷ assoc X' Z S) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ ((assocNat g (𝟙 Z) (𝟙 S)).hom ≫ (assocNat g (𝟙 Z) (𝟙 S)).inv) ⊗≫
        𝟙 _ :
        assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ⟶
          assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) := by
  calc _ = (𝟙 _ ⊗≫
        ((assocNat (𝟙 S) g (𝟙 Z)).inv ≫ (assocNat (𝟙 S) g (𝟙 Z)).hom) ▷ (braid S (X' ⊗ Z) ≫ assoc X' Z S) ⊗≫
        assoc S X Z ◁ ((braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom ▷ assoc X' Z S) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ (assocNat g (𝟙 Z) (𝟙 S)).hom ⊗≫
        ((hexR S X Z).hom ≫ (hexR S X Z).inv) ▷ (g ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ (assocNat g (𝟙 Z) (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ⟶
          assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) := by
        bicategory
    _ = (𝟙 _ ⊗≫
        assoc S X Z ◁ ((braidNat (𝟙 S) (g ⊗ₘ 𝟙 Z)).hom ▷ assoc X' Z S) ⊗≫
        (assoc S X Z ≫ braid S (X ⊗ Z)) ◁ ((assocNat g (𝟙 Z) (𝟙 S)).hom ≫ (assocNat g (𝟙 Z) (𝟙 S)).inv) ⊗≫
        𝟙 _ :
        assoc S X Z ≫ (𝟙 S ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫ braid S (X' ⊗ Z) ≫ assoc X' Z S ⟶
          assoc S X Z ≫ braid S (X ⊗ Z) ≫ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 S) ≫ assoc X' Z S) := by
        rw [Iso.inv_hom_id, Iso.hom_inv_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
