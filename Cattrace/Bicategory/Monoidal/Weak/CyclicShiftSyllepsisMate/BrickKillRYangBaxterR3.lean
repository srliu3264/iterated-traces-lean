import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a

/-!
# BRK-Kᵐ, region 3: the mirror chain's Yang–Baxter cell `breenFramedIsoMirrorR` unfolded

Proof region of the brick `braid_killR_through_yangBaxter_eq` (BrickKillRYangBaxter.lean; G1 hand BB, 2026-12-02; Stage 3 of the mirror node
`lem_cyclic_shift_braiding_syllepsis_compat_mirror`; CS's fit of 2026-12-02: twins at the lower argument lists). It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of LA's region BrickKillYangBaxterR3 (md5 71d95b62): `(breenFramedIsoMirrorR Z Y X).hom` and `.inv` as chains of `hexR`, the frame cells of `a ⊣ a•`, the
second-slot slide `braidNat (𝟙 Z) (braid Y X)` and one variation (`hexRVarLast`, resp. `hexRVarFirst`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The letterwise mirror of `breenFramedIsoMirror_hom_unfold` (BrickKillYangBaxterR3), at the same arguments. -/
theorem breenFramedIsoMirrorR_hom_unfold (X Y Z : B) :
    (breenFramedIsoMirrorR Z Y X).hom = 𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
      (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
      assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ assoc X Y Z) ⊗≫
      (hexRVarLast Z Y X).hom ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) ⊗≫
      𝟙 _ := by
  simp only [breenFramedIsoMirrorR, hexRVarFirst, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeft_comp, Category.assoc]
  bicategory

/-- The letterwise mirror of `breenFramedIsoMirror_inv_unfold` (BrickKillYangBaxterR3), at the same arguments. -/
theorem breenFramedIsoMirrorR_inv_unfold (X Y Z : B) :
    (breenFramedIsoMirrorR Z Y X).inv = 𝟙 _ ⊗≫ (hexR Z Y X).inv ▷ (assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) ⊗≫
      (assoc Z Y X ≫ braid Z (Y ⊗ X)) ◁ ((assocUnit Y X Z).inv ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z)) ⊗≫
      assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).inv ▷ assoc X Y Z) ⊗≫
      (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ (hexRVarFirst Z X Y).hom ⊗≫
      𝟙 _ := by
  simp only [breenFramedIsoMirrorR, hexRVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

