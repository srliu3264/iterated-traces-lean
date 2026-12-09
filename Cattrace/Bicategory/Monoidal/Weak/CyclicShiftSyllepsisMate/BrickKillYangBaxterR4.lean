import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR3
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# BRK-K, region 4: the LEFT side of the brick in normal form

Helper for the brick BRK-K (`BrickKillYangBaxter`; G1 hand LA, 2026-11-18). The LEFT side — `breenFramedIsoMirror X Y Z` on the first six letters,
`assocCounit Z Y X`, the kill `Z ⊗ ν_{X,Y}`, `(assocUnit Z X Y)⁻¹` — brought to the normal form "closing (`hexS Y X Z` inverted, `(assocUnit Y X Z)⁻¹`,
`assocCounit Z Y X`), the block-level core (`braidNat (b_{X,Y}) (𝟙 Z)` then `Z ⊗ ν_{X,Y}`, under `a•_{X,Y,Z} ◁ − ▷ a•_{Z,X,Y}`), the opening `hexS X Y Z`":
`breenFramedIsoMirror_hom_unfold`, three whisker exchanges (the cancellation `assocCounit Z Y X` past the opening and the slide; the kill past the
opening), and `hexSVarLast_assocUnit_inv_eq_hexS` for the opening. Binder `[SyllepticMonoidalBicategoryStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The LEFT side of BRK-K in normal form. -/
theorem braid_kill_yangBaxter_left_normal (X Y Z : B) :
    (𝟙 _ ⊗≫
        (breenFramedIsoMirror X Y Z).hom ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁
          ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
          ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫
        𝟙 _ :
        assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ≫ assocInv Y Z X ≫ (braid Y Z ⊗ₘ 𝟙 X) ≫
            assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ⟶
          (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) =
    𝟙 _ ⊗≫
      (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
        ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
      (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
        (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
      (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁
        ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
      assocInv X Y Z ◁ ((𝟙 _ ⊗≫ (braidNat (braid X Y) (𝟙 Z)).hom ▷ (𝟙 Z ⊗ₘ braid Y X) ⊗≫
          braid (X ⊗ Y) Z ◁ (whiskerLeftEquivCounit Z (syllepsis X Y)).hom ⊗≫ 𝟙 _ :
          (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X) ⟶ braid (X ⊗ Y) Z) ▷ assocInv Z X Y) ⊗≫
      (hexS X Y Z).hom ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange (hexSVarLast X Y Z).hom
    ((𝟙 Z ⊗ₘ braid X Y) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))
  have ex2 := whisker_exchange (braidNat (braid X Y) (𝟙 Z)).hom ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y))
  have ex3 := whisker_exchange (hexSVarLast X Y Z).hom ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y)
  rw [breenFramedIsoMirror_hom_unfold]
  calc _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷
          (assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((hexSVarLast X Y Z).hom ▷
            ((𝟙 Z ⊗ₘ braid X Y) ≫ (assocInv Z Y X ≫ assoc Z Y X) ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ≫
          ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
            ((𝟙 Z ⊗ₘ braid X Y) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
          ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷
          (assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁
            ((𝟙 Z ⊗ₘ braid X Y) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y))) ≫
          (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ 𝟙 _ ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
          ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ := by
        rw [ex1]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁
          ((braidNat (braid X Y) (𝟙 Z)).hom ▷ ((assocInv Z Y X ≫ assoc Z Y X) ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ≫
            (braid (X ⊗ Y) Z ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y))) ⊗≫
        (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
          ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁
          (((braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ≫
            (braidNat (braid X Y) (𝟙 Z)).hom ▷ (𝟙 _ ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (hexSVarLast X Y Z).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
          ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ := by
        rw [ex2]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁
          ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((hexSVarLast X Y Z).hom ▷ (((𝟙 Z ⊗ₘ braid X Y) ≫ (𝟙 Z ⊗ₘ braid Y X)) ≫ assocInv Z X Y) ≫
          ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y) ◁
            ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y)) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁
          ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((braidNat (braid X Y) (𝟙 Z)).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        ((assocInv X Y Z ≫ braid (X ⊗ Y) Z) ◁ ((whiskerLeftEquivCounit Z (syllepsis X Y)).hom ▷ assocInv Z X Y) ≫
          (hexSVarLast X Y Z).hom ▷ (𝟙 _ ≫ assocInv Z X Y)) ⊗≫
        ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ := by
        rw [ex3]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁
          ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷
          (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁
          ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((𝟙 _ ⊗≫ (braidNat (braid X Y) (𝟙 Z)).hom ▷ (𝟙 Z ⊗ₘ braid Y X) ⊗≫
            braid (X ⊗ Y) Z ◁ (whiskerLeftEquivCounit Z (syllepsis X Y)).hom ⊗≫ 𝟙 _ :
            (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X) ⟶ braid (X ⊗ Y) Z) ▷ assocInv Z X Y) ⊗≫
        (𝟙 _ ⊗≫ (hexSVarLast X Y Z).hom ▷ assocInv Z X Y ⊗≫
          ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ◁ (assocUnit Z X Y).inv ⊗≫ 𝟙 _ :
          assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y ⟶ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = _ := by rw [hexSVarLast_assocUnit_inv_eq_hexS]

end BraidedMonoidalBicategory
end Cattrace
