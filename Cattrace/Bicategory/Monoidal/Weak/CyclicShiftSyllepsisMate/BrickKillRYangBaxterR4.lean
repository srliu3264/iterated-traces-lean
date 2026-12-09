import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR3
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# BRK-Kᵐ, region 4: the left side in normal form

Proof region of the brick `braid_killR_through_yangBaxter_eq` (BrickKillRYangBaxter.lean; G1 hand BB, 2026-12-02; Stage 3 of the mirror node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; CS's fit of 2026-12-02: twins at the lower argument lists). It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of LA's region BrickKillYangBaxterR4 (md5 0921b1de): the LEFT side of the brick (the Yang–Baxter cell, the frame cells, the kill under `− ⊗ Z`) reduced to the
block-level composite around `hexR Z Y X` by three `whisker_exchange`s and `hexRVarLast_assocCounit_eq_hexR`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braid_kill_yangBaxter_left_normal` (BrickKillYangBaxterR4), at the same arguments. -/
theorem braid_killR_yangBaxter_left_normal (X Y Z : B) :
    (𝟙 _ ⊗≫ (breenFramedIsoMirrorR Z Y X).hom ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ⊗≫
      ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫
      ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
      𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) =
      𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
      assoc Z Y X ◁ ((𝟙 _ ⊗≫ (braidNat (𝟙 Z) (braid Y X)).hom ▷ (braid X Y ⊗ₘ 𝟙 Z) ⊗≫ braid Z (Y ⊗ X) ◁ (whiskerRightEquivCounit (syllepsis Y X) Z).hom ⊗≫ 𝟙 _ : (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z) ⟶ braid Z (Y ⊗ X)) ▷ assoc Y X Z) ⊗≫
      (hexR Z Y X).hom ⊗≫ 𝟙 _ := by
  have ex1 := whisker_exchange (hexRVarLast Z Y X).hom ((braid Y X ⊗ₘ 𝟙 Z) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))
  have ex2 := whisker_exchange (braidNat (𝟙 Z) (braid Y X)).hom ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z))
  have ex3 := whisker_exchange (hexRVarLast Z Y X).hom ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z)
  rw [breenFramedIsoMirrorR_hom_unfold]
  calc _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
        (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
        assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ (assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
        ((hexRVarLast Z Y X).hom ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ (assoc X Y Z ≫ assocInv X Y Z) ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)))) ⊗≫
        ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫
        ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ (assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          ((assoc Z Y X ≫ braid Z (Y ⊗ X)) ◁ ((braid Y X ⊗ₘ 𝟙 Z) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z))) ≫ (hexRVarLast Z Y X).hom ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ 𝟙 _ ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
          𝟙 _ := by
        rw [ex1]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ ((assoc X Y Z ≫ assocInv X Y Z) ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≫ (braid Z (Y ⊗ X) ≫ (braid Y X ⊗ₘ 𝟙 Z)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z))) ⊗≫
          (hexRVarLast Z Y X).hom ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ (((𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ≫ (braidNat (𝟙 Z) (braid Y X)).hom ▷ (𝟙 _ ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (hexRVarLast Z Y X).hom ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
          𝟙 _ := by
        rw [ex2]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          ((hexRVarLast Z Y X).hom ▷ (((braid Y X ⊗ₘ 𝟙 Z) ≫ (braid X Y ⊗ₘ 𝟙 Z)) ≫ assoc Y X Z) ≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z)) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          ((assoc Z Y X ≫ braid Z (Y ⊗ X)) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ≫ (hexRVarLast Z Y X).hom ▷ (𝟙 _ ≫ assoc Y X Z)) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
          𝟙 _ := by
        rw [ex3]
    _ = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((hexR Z X Y).inv ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
          assoc Z Y X ◁ ((𝟙 _ ⊗≫ (braidNat (𝟙 Z) (braid Y X)).hom ▷ (braid X Y ⊗ₘ 𝟙 Z) ⊗≫ braid Z (Y ⊗ X) ◁ (whiskerRightEquivCounit (syllepsis Y X) Z).hom ⊗≫ 𝟙 _ : (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z) ⟶ braid Z (Y ⊗ X)) ▷ assoc Y X Z) ⊗≫
          (𝟙 _ ⊗≫ (hexRVarLast Z Y X).hom ▷ assoc Y X Z ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
          𝟙 _ : assoc Z Y X ≫ braid Z (Y ⊗ X) ≫ assoc Y X Z ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by rw [hexRVarLast_assocCounit_eq_hexR]

end BraidedMonoidalBicategory
end Cattrace

