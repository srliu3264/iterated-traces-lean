import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-A, region 4: `braid_slide_assoc_r4`

Proof region of the brick `braid_slide_assoc_eq_blocks` (BrickSlideAssoc.lean; G1 hand LA, 2026-11-18; Stage 3 of
`lem_cyclic_shift_braiding_syllepsis_compat`, DESIGN57.md §7.6.R2 (I.2)). The pairs `L4 L4⁻¹` (`hexR X Y (Z⊗W)`) and `L3 L3⁻¹` (`π_{X,Y,Z,W}`) cancel: the slide `L2` alone remains. Standalone (both sides explicit; the untouched factors wrapped in
`fixedT k` (Cattrace.Bicategory.FixedAtomTag) so that `bicategory` works on the window only); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The pairs `L4 L4⁻¹` (`hexR X Y (Z⊗W)`) and `L3 L3⁻¹` (`π_{X,Y,Z,W}`) cancel: the slide `L2` alone remains. -/
theorem braid_slide_assoc_r4 (X Y Z W : B) :
    (𝟙 _ ⊗≫
        fixedT 3 (𝟙 _ ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
          (pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            assoc (X ⊗ Y) Z W ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        fixedT 4 (𝟙 _ ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          assoc (X ⊗ Y) Z W ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
    (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
  calc _ = (𝟙 _ ⊗≫
        fixedT 5 (𝟙 _ ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
          (pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        simp only [fixedT_eq 3, fixedT_eq 4, fixedT_eq 5]
        bicategory
    _ = (𝟙 _ ⊗≫
        fixedT 5 (𝟙 _ ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
          (pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ (((hexR X Y (Z ⊗ W)).hom ≫ (hexR X Y (Z ⊗ W)).inv) ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        bicategory
    _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((pentagonator X Y Z W).hom ≫ (pentagonator X Y Z W).inv) ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        rw [Iso.hom_inv_id]
        simp only [fixedT_eq 5]
        bicategory
    _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        rw [Iso.hom_inv_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
