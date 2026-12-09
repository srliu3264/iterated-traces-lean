import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR3
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# BRK-K, region 5: the RIGHT side of the brick in normal form

Helper for the brick BRK-K (`BrickKillYangBaxter`; G1 hand LA, 2026-11-18). The RIGHT side — `(breenFramedIsoMirror Y X Z)⁻¹` on the last six letters,
`(assocUnit Y X Z)⁻¹`, the kill `ν_{X,Y} ⊗ Z`, `assocCounit X Y Z` — brought to the same normal form as the LEFT side (`BrickKillYangBaxterR4`), with the
block-level core `(braidNat (b_{Y,X}) (𝟙 Z))⁻¹` then `ν_{X,Y} ⊗ Z`: `breenFramedIsoMirror_inv_unfold`, four whisker exchanges (the cancellation
`(assocUnit Y X Z)⁻¹` past the opening, the slide and the cancellation `assocCounit Z Y X`; the kill past the opening), and
`hexSVarFirst_assocCounit_eq_hexS` for the opening. Binder `[SyllepticMonoidalBicategoryStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The RIGHT side of BRK-K in normal form. -/
theorem braid_kill_yangBaxter_right_normal (X Y Z : B) :
    (𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (breenFramedIsoMirror Y X Z).inv ⊗≫
        assocInv X Y Z ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ ((assocUnit Y X Z).inv ▷
          ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)))) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷
          (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫
        (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫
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
      assocInv X Y Z ◁ ((𝟙 _ ⊗≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (braid Y X) (𝟙 Z)).inv ⊗≫
          (whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ braid (X ⊗ Y) Z ⊗≫ 𝟙 _ :
          (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X) ⟶ braid (X ⊗ Y) Z) ▷ assocInv Z X Y) ⊗≫
      (hexS X Y Z).hom ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange (assocUnit Y X Z).inv ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom)
  have ex2 := whisker_exchange (assocUnit Y X Z).inv ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)
  have ex3 := whisker_exchange (assocUnit Y X Z).inv (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))
  have ex4 := whisker_exchange (whiskerRightEquivCounit (syllepsis X Y) Z).hom (hexSVarFirst X Y Z).hom
  rw [breenFramedIsoMirror_inv_unfold]
  calc _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom) ≫ (assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)))) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) Z ≫ assocInv Z X Y)) ≫ 𝟙 _ ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom)) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        rw [ex1]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y) ≫ (assocUnit Y X Z).inv ▷ (((braid Y X ⊗ₘ 𝟙 Z) ≫ braid (X ⊗ Y) Z) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 _ ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom)) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ ((braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X)) ≫ assocInv Z X Y) ≫ 𝟙 _ ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 _ ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom)) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        rw [ex2]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assoc Y X Z ≫ assocInv Y X Z) ◁ (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y))) ≫ (assocUnit Y X Z).inv ▷ (braid (Y ⊗ X) Z ≫ (𝟙 _ ≫ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 _ ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 _ ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom)) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ (braid (Y ⊗ X) Z ≫ ((assocInv Z Y X ≫ assoc Z Y X) ≫ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y))) ≫ 𝟙 _ ◁ (braid (Y ⊗ X) Z ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)))) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 _ ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ (𝟙 _ ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ (hexSVarFirst X Y Z).hom)) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        rw [ex3]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ (((braid X Y ⊗ₘ 𝟙 Z) ≫ (braid Y X ⊗ₘ 𝟙 Z)) ◁ (hexSVarFirst X Y Z).hom ≫ (whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (assoc X Y Z ≫ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y))) ⊗≫
        (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((braid X Y ⊗ₘ 𝟙 Z) ◁ ((braidNat (braid Y X) (𝟙 Z)).inv ▷ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ≫ 𝟙 _ ◁ (hexSVarFirst X Y Z).hom) ⊗≫
        (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        rw [ex4]
    _ = 𝟙 _ ⊗≫
        (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ ((hexS Y X Z).inv ▷ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z)) ◁ ((assocUnit Y X Z).inv ▷ (braid (Y ⊗ X) Z ≫ assocInv Z Y X ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z) ◁ ((assocCounit Z Y X).hom ▷ ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y)) ⊗≫
        assocInv X Y Z ◁ ((𝟙 _ ⊗≫ (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (braid Y X) (𝟙 Z)).inv ⊗≫ (whiskerRightEquivCounit (syllepsis X Y) Z).hom ▷ braid (X ⊗ Y) Z ⊗≫ 𝟙 _ :
          (braid X Y ⊗ₘ 𝟙 Z) ≫ braid (Y ⊗ X) Z ≫ (𝟙 Z ⊗ₘ braid Y X) ⟶ braid (X ⊗ Y) Z) ▷ assocInv Z X Y) ⊗≫
        (𝟙 _ ⊗≫ assocInv X Y Z ◁ (hexSVarFirst X Y Z).hom ⊗≫ (assocCounit X Y Z).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ :
          assocInv X Y Z ≫ braid (X ⊗ Y) Z ≫ assocInv Z X Y ⟶ (𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y ≫ (braid X Z ⊗ₘ 𝟙 Y)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [hexSVarFirst_assocCounit_eq_hexS]

end BraidedMonoidalBicategory
end Cattrace
