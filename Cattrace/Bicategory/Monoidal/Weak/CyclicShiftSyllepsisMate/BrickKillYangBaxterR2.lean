import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t

/-!
# BRK-K, region 2: the core — kill transfer through the first-slot slides, at the block level

Helper for the brick BRK-K (`BrickKillYangBaxter`; G1 hand LA, 2026-11-18). On `(b_{X,Y} ⊗ Z) ⊙ b_{Y⊗X,Z} ⊙ (Z ⊗ b_{Y,X}) ⟶ b_{X⊗Y,Z}`: the slide of
`b_{X,Y}` across `Z` (`braidNat (b_{X,Y}) (𝟙 Z)`) followed by the kill `Z ⊗ ν_{X,Y}` equals the slide of `b_{Y,X}` backwards (`(braidNat (b_{Y,X}) (𝟙 Z))⁻¹`)
followed by the kill `ν_{X,Y} ⊗ Z`. This is the landed `braidNat_counit_paste_snd_weak Z (syllepsis X Y)` (`CyclicShiftMirrorSyllepsisMate/Region5t`:
the paste of the two first-slot squares closed by `whiskerLeftEquivCounit Z ν` equals `whiskerRightEquivCounit ν Z` closed), with the square
`braidNat (b_{Y,X}) (𝟙 Z)` moved to the other side. Binder `[SyllepticMonoidalBicategoryStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The core of BRK-K at the block level: slide `b_{X,Y}` then `Z ⊗ ν_{X,Y}` = slide `b_{Y,X}` back then `ν_{X,Y} ⊗ Z`. -/
theorem braid_kill_core_fst (X Y Z : B) :
    (𝟙 _ ⊗≫ (braidNat (braid X Y) (𝟙 Z)).hom ▷ (𝟙 Z ⊗ₘ braid Y X) ⊗≫
        braid (X ⊗ Y) Z ◁ (whiskerLeftEquivCounit Z (syllepsis X Y)).hom ⊗≫ 𝟙 _ :
        (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X) ⟶ braid (X ⊗ Y) Z) =
    (𝟙 _ ⊗≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (braid Y X) (𝟙 Z)).inv ⊗≫
        (whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ braid (X ⊗ Y) Z ⊗≫ 𝟙 _ :
        (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X) ⟶ braid (X ⊗ Y) Z) := by
  have H := braidNat_counit_paste_snd_weak Z (syllepsis X Y)
  rw [squarePaste_hom] at H
  simp only [Category.assoc] at H
  calc _ = 𝟙 _ ⊗≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ≫ (braidNat (braid Y X) (𝟙 Z)).hom) ⊗≫
          (braidNat (braid X Y) (𝟙 Z)).hom ▷ (𝟙 Z ⊗ₘ braid Y X) ⊗≫
          braid (X ⊗ Y) Z ◁ (whiskerLeftEquivCounit Z (syllepsis X Y)).hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (braid Y X) (𝟙 Z)).inv ⊗≫
          ((α_ _ _ _).hom ≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (braid Y X) (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫
            (braidNat (braid X Y) (𝟙 Z)).hom ▷ (𝟙 Z ⊗ₘ braid Y X) ≫ (α_ _ _ _).hom ≫
            braid (X ⊗ Y) Z ◁ (whiskerLeftEquivCounit Z (syllepsis X Y)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (braid Y X) (𝟙 Z)).inv ⊗≫
          ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ braid (X ⊗ Y) Z ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫ 𝟙 _ := by
        rw [H]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
