import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t

/-!
# BRK-Kᵐ, region 2: the core at the block level (second slot)

Proof region of the brick `braid_killR_through_yangBaxter_eq` (BrickKillRYangBaxter.lean; G1 hand BB, 2026-12-02; Stage 3 of the mirror node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; CS's fit of 2026-12-02: twins at the lower argument lists). It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of LA's region BrickKillYangBaxterR2 (md5 548011da): slide `b_{Y,X}` in the SECOND slot then `ν_{Y,X} ⊗ Z` = slide `b_{X,Y}` back then `Z ⊗ ν_{Y,X}` — the
pseudonaturality of the braiding in its second slot at the 2-cell `ν`, CR's landed `braidNat_counit_paste_weak` (lower Region5t), as LA's core is the
first-slot `braidNat_counit_paste_snd_weak`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braid_kill_core_fst` (BrickKillYangBaxterR2), at the same arguments. -/
theorem braid_kill_core_snd (X Y Z : B) :
    (𝟙 _ ⊗≫ (braidNat (𝟙 Z) (braid Y X)).hom ▷ (braid X Y ⊗ₘ 𝟙 Z) ⊗≫
      braid Z (Y ⊗ X) ◁ (whiskerRightEquivCounit (syllepsis Y X) Z).hom ⊗≫
      𝟙 _ : (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z) ⟶
      braid Z (Y ⊗ X)) = (𝟙 _ ⊗≫ (𝟙 Z ⊗ₘ braid Y X) ◁ (braidNat (𝟙 Z) (braid X Y)).inv ⊗≫
      (whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ braid Z (Y ⊗ X) ⊗≫
      𝟙 _ : (𝟙 Z ⊗ₘ braid Y X) ≫ braid Z (X ⊗ Y) ≫ (braid X Y ⊗ₘ 𝟙 Z) ⟶
      braid Z (Y ⊗ X)) := by
  have H := braidNat_counit_paste_weak Z (syllepsis Y X)
  rw [squarePaste_hom] at H
  simp only [Category.assoc] at H
  calc _ = 𝟙 _ ⊗≫ (𝟙 Z ⊗ₘ braid Y X) ◁ ((braidNat (𝟙 Z) (braid X Y)).inv ≫ (braidNat (𝟙 Z) (braid X Y)).hom) ⊗≫
        (braidNat (𝟙 Z) (braid Y X)).hom ▷ (braid X Y ⊗ₘ 𝟙 Z) ⊗≫
        braid Z (Y ⊗ X) ◁ (whiskerRightEquivCounit (syllepsis Y X) Z).hom ⊗≫
        𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Z ⊗ₘ braid Y X) ◁ (braidNat (𝟙 Z) (braid X Y)).inv ⊗≫
          ((α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ braid Y X) ◁ (braidNat (𝟙 Z) (braid X Y)).hom ≫ (α_ _ _ _).inv ≫ (braidNat (𝟙 Z) (braid Y X)).hom ▷ (braid X Y ⊗ₘ 𝟙 Z) ≫ (α_ _ _ _).hom ≫ braid Z (Y ⊗ X) ◁ (whiskerRightEquivCounit (syllepsis Y X) Z).hom) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Z ⊗ₘ braid Y X) ◁ (braidNat (𝟙 Z) (braid X Y)).inv ⊗≫
          ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ braid Z (Y ⊗ X) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫
          𝟙 _ := by
        rw [H]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

