import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR3
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# BRK-Kᵐ, region 5: the right side in normal form

Proof region of the brick `braid_killR_through_yangBaxter_eq` (BrickKillRYangBaxter.lean; G1 hand BB, 2026-12-02; Stage 3 of the mirror node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; CS's fit of 2026-12-02: twins at the lower argument lists). It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of LA's region BrickKillYangBaxterR5 (md5 f3e3f138): the RIGHT side of the brick reduced to the block-level composite around `hexR Z Y X` by four
`whisker_exchange`s and `hexRVarFirst_assocUnit_inv_eq_hexR`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braid_kill_yangBaxter_right_normal` (BrickKillYangBaxterR5), at the same arguments. -/
theorem braid_killR_yangBaxter_right_normal (X Y Z : B) :
    (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (breenFramedIsoMirrorR Z X Y).inv ⊗≫
      assoc Z Y X ◁ ((𝟙 Z ⊗ₘ braid Y X) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)))) ⊗≫
      assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
      (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
      𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) =
      𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      assoc Z Y X ◁ ((𝟙 _ ⊗≫ (𝟙 Z ⊗ₘ braid Y X) ◁ (braidNat (𝟙 Z) (braid X Y)).inv ⊗≫ (whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ braid Z (Y ⊗ X) ⊗≫ 𝟙 _ : (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z) ⟶ braid Z (Y ⊗ X)) ▷ assoc Y X Z) ⊗≫
      (hexR Z Y X).hom ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange (assocCounit Z X Y).hom ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom)
  have ex2 := whisker_exchange (assocCounit Z X Y).hom ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)
  have ex3 := whisker_exchange (assocCounit Z X Y).hom (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))
  have ex4 := whisker_exchange (whiskerLeftEquivCounit Z (syllepsis Y X)).hom (hexRVarFirst Z Y X).hom
  rw [breenFramedIsoMirrorR_inv_unfold]
  calc _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
        (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
        (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
        (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom) ≫ (assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)))) ⊗≫
        assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
        (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ (braid Z (Y ⊗ X) ≫ assoc Y X Z)) ≫ 𝟙 _ ◁ ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom)) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        rw [ex1]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z) ≫ (assocCounit Z X Y).hom ▷ (((𝟙 Z ⊗ₘ braid X Y) ≫ braid Z (Y ⊗ X)) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 _ ◁ ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom)) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z)) ≫ assoc Y X Z) ≫ 𝟙 _ ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 _ ◁ ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom)) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        rw [ex2]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocInv Z X Y ≫ assoc Z X Y) ◁ (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z))) ≫ (assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ (𝟙 _ ≫ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 _ ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 _ ◁ ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom)) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ ((assoc X Y Z ≫ assocInv X Y Z) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z))) ≫ 𝟙 _ ◁ (braid Z (X ⊗ Y) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 _ ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (𝟙 _ ◁ ((𝟙 Z ⊗ₘ braid X Y) ◁ (hexRVarFirst Z Y X).hom)) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        rw [ex3]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((𝟙 Z ⊗ₘ braid Y X) ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ (((𝟙 Z ⊗ₘ braid Y X) ≫ (𝟙 Z ⊗ₘ braid X Y)) ◁ (hexRVarFirst Z Y X).hom ≫ (whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((𝟙 Z ⊗ₘ braid Y X) ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ▷ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (braid Z (Y ⊗ X) ≫ assoc Y X Z) ≫ 𝟙 _ ◁ (hexRVarFirst Z Y X).hom) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        rw [ex4]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((𝟙 _ ⊗≫ (𝟙 Z ⊗ₘ braid Y X) ◁ (braidNat (𝟙 Z) (braid X Y)).inv ⊗≫ (whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ braid Z (Y ⊗ X) ⊗≫ 𝟙 _ : (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z) ⟶ braid Z (Y ⊗ X)) ▷ assoc Y X Z) ⊗≫
          (𝟙 _ ⊗≫ assoc Z Y X ◁ (hexRVarFirst Z Y X).hom ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ : assoc Z Y X ≫ braid Z (Y ⊗ X) ≫ assoc Y X Z ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by rw [hexRVarFirst_assocUnit_inv_eq_hexR]

end BraidedMonoidalBicategory
end Cattrace

