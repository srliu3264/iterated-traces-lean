import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-A, region 1b: `braid_slide_assoc_r1b`

Proof region of the brick `braid_slide_assoc_eq_blocks` (BrickSlideAssoc.lean; G1 hand LA, 2026-11-18; Stage 3 of
`lem_cyclic_shift_braiding_syllepsis_compat`, DESIGN57.md §7.6.R2 (I.2)). The axiom `shuffle_1_3 X Y Z W` read backwards inside the grouped form, then the inverse pairs laid out: `L1⁻¹ L1 [L2 L3 L4 L5] L6 L6⁻¹ [L5⁻¹ L4⁻¹ L3⁻¹]`. Standalone (both sides explicit; the untouched factors wrapped in
`fixedT k` (Cattrace.Bicategory.FixedAtomTag) so that `bicategory` works on the window only); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The axiom `shuffle_1_3 X Y Z W` read backwards inside the grouped form, then the inverse pairs laid out: `L1⁻¹ L1 [L2 L3 L4 L5] L6 L6⁻¹ [L5⁻¹ L4⁻¹ L3⁻¹]`. -/
theorem braid_slide_assoc_r1b (X Y Z W : B) :
    (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).hom ⊗≫
        (𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫ assoc Y Z (W ⊗ X)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR X (Y ⊗ Z) W).hom ▷ assoc Y Z (W ⊗ X)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ assoc (Y ⊗ Z) X W ◁ ((tensorIdLeft Y Z (braid X W)).inv ▷ assoc Y Z (W ⊗ X) ≫ (assocNat (𝟙 Y) (𝟙 Z) (braid X W)).hom) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y Z X W).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
        (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷ (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).hom ▷ ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁ (tensorLeftIso₃₃ Y (hexR X Z W)).inv ⊗≫
        𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).hom) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) =
    (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).hom ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).inv ⊗≫
        fixedT 1 (𝟙 _ ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
          (pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          (assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).inv ≫ (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ X) Z W ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        fixedT 2 (𝟙 _ ⊗≫
          ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).hom) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ X) Z W ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
  calc _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).hom ⊗≫
        (𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫ assoc Y Z (W ⊗ X)) ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).inv ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        (pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).inv ≫ (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).hom) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        rw [BraidedMonoidalBicategoryWeak.shuffle_1_3 X Y Z W]
    _ = (𝟙 _ ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).hom ⊗≫
        (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁ (pentagonator Y Z W X).inv ⊗≫
        fixedT 1 (𝟙 _ ⊗≫
          (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
          (pentagonator X Y Z W).hom ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          (assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).inv ≫ (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ X) Z W ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ ((pentagonator Y X Z W).hom ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
        fixedT 2 (𝟙 _ ⊗≫
          ((assocNat (braid X Y) (𝟙 Z) (𝟙 W)).hom ≫ assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).hom) ▷ (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).inv ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          (pentagonator X Y Z W).inv ▷ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
          𝟙 _ :
          ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ X) Z W ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
            (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
        𝟙 _ :
        (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ (assoc Y Z W ⊗ₘ 𝟙 X) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) ⟶
          (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
        simp only [fixedT_eq 1, fixedT_eq 2]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
