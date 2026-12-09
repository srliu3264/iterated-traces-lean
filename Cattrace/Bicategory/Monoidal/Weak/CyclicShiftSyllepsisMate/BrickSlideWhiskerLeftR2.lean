import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.FixedAtomTag

/-!
# BRK-Y (left), region 2: `braid_slide_whiskerLeft_r2`

Proof region of the brick (G1 hand LA, 2026-11-18; Stage 3 of `lem_cyclic_shift_braiding_syllepsis_compat`, DESIGN57.md §7.6.R2 (II.5)). The modification axiom `hexagonR_naturality` applied, then `hexRSrcNat` unfolded: the slide appears between the `a`-squares, with the three cancelling pairs around it.
Standalone (both sides explicit chains of landed cells); the brick module chains the regions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The modification axiom `hexagonR_naturality` applied, then `hexRSrcNat` unfolded: the slide appears between the `a`-squares, with the three cancelling pairs around it. -/
theorem braid_slide_whiskerLeft_r2 (S X : B) {Y Y' : B} (h : Y ⟶ Y') :
    (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        (((𝟙 S ⊗ₘ 𝟙 X) ⊗ₘ h) ◁ (hexR S X Y').hom ≫ (hexRTgtNat (𝟙 S) (𝟙 X) h).hom) ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) =
    (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).hom ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        assoc S X Y ◁ ((braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom ▷ assoc X Y' S) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).hom ⊗≫
        (hexR S X Y).hom ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
  calc _ = (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        ((hexRSrcNat (𝟙 S) (𝟙 X) h).hom ≫ (hexR S X Y).hom ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S))) ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
        rw [BraidedMonoidalBicategoryHexStructWeak.hexagonR_naturality]
    _ = (𝟙 _ ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).inv ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        (assocNat (𝟙 S) (𝟙 X) h).hom ▷ (braid S (X ⊗ Y') ≫ assoc X Y' S) ⊗≫
        assoc S X Y ◁ ((braidNat (𝟙 S) (𝟙 X ⊗ₘ h)).hom ▷ assoc X Y' S) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).hom ⊗≫
        (hexR S X Y).hom ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (hexR S X Y).inv ▷ (𝟙 X ⊗ₘ (h ⊗ₘ 𝟙 S)) ⊗≫
        (assoc S X Y ≫ braid S (X ⊗ Y)) ◁ (assocNat (𝟙 X) h (𝟙 S)).inv ⊗≫
        𝟙 _ :
        assoc S X Y ≫ (𝟙 S ⊗ₘ (𝟙 X ⊗ₘ h)) ≫ braid S (X ⊗ Y') ≫ assoc X Y' S ⟶
          assoc S X Y ≫ braid S (X ⊗ Y) ≫ ((𝟙 X ⊗ₘ h) ⊗ₘ 𝟙 S) ≫ assoc X Y' S) := by
        simp only [hexRSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
