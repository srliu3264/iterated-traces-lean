import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.BrickBreenBridge
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t

/-!
# BRK-K′ᵐ: a kill transferred through a Yang–Baxter, second chirality, right strand (equality of isomorphisms)

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin
at the lower argument list, beside the lower brick). The right-strand twin of CR's BRK-K′ (`braid_kill_through_yangBaxter_second_eq X Y Z`,
BrickKillYangBaxterSecond, md5 0c7eeb6f): the killed strands are both passed BY the strand `X`, here from the right — on the letterwise image of the word
`ZY · XY · XZ · YZ`, the mirror chain's Yang–Baxter cell `breenFramedIsoMirrorR Z Y X` then the kill `ν_{Y,Z}` under `− ⊗ X`
(`whiskerRightEquivCounit (syllepsis Y Z) X`) equals `(breenFramedIsoMirrorR Y Z X)⁻¹` then `ν_{Y,Z}` under `X ⊗ −`. It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of CR's statement and proof: the private bridge `bfmR_inv_eq_RB` reads `(breenFramedIsoMirrorR Z Y X)⁻¹` through the Breen bridge
`braidNat_fst_eq_viaBreenR Z Y X` (BrickBreenBridge; CR's reads `braidNat_snd_eq_viaBreen X Y Z`) as the closing `hexSVar₁`, the FIRST-slot slide
`braidNat (braid Z Y) (𝟙 X)`, the opening `hexSVar₁`; what remains is the first-slot pseudonaturality of `b` at `ν`, the landed
`braidNat_counit_paste_snd_weak` (mirror Region5t). Binder `[SyllepticMonoidalBicategoryStructWeak B]`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- `(breenFramedIsoMirrorR Z Y X)⁻¹` through the Breen bridge `braidNat_fst_eq_viaBreenR`: the closing `(hexSVar₁ Y Z X)⁻¹`, the first-slot naturality
`b_{(b_{Z,Y}, U_X)}`, the opening `hexSVar₁ Z Y X` (the mirror of CR's `bfm_inv_eq_RB`). -/
private theorem bfmR_inv_eq_RB (X Y Z : B) :
    (breenFramedIsoMirrorR Z Y X).inv = 𝟙 _ ⊗≫ (braid Z Y ⊗ₘ 𝟙 X) ◁ (hexSVar₁ Y Z X).inv ⊗≫
      (braidNat (braid Z Y) (𝟙 X)).hom ⊗≫ (hexSVar₁ Z Y X).hom ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫
      𝟙 _ := by
  have h := congrArg Iso.hom (braidNat_fst_eq_viaBreenR Z Y X)
  simp only [braidNatFstViaBreenR, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight] at h
  rw [← cancel_epi ((braid Z Y ⊗ₘ 𝟙 X) ◁ (hexSVar₁ Y Z X).hom), ← cancel_mono (assoc Z Y X ◁ (𝟙 Z ⊗ₘ braid Y X) ◁ assocInv Z X Y ◁ (α_ (braid Z X ⊗ₘ 𝟙 Y) (assoc X Z Y) (𝟙 X ⊗ₘ braid Z Y)).inv ≫ assoc Z Y X ◁ (𝟙 Z ⊗ₘ braid Y X) ◁ (α_ (assocInv Z X Y) ((braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y) (𝟙 X ⊗ₘ braid Z Y)).inv ≫ assoc Z Y X ◁ (α_ (𝟙 Z ⊗ₘ braid Y X) (assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y) (𝟙 X ⊗ₘ braid Z Y)).inv ≫ (α_ (assoc Z Y X) ((𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y) (𝟙 X ⊗ₘ braid Z Y)).inv ≫ (hexSVar₁ Z Y X).inv ▷ (𝟙 X ⊗ₘ braid Z Y))]
  simp only [Category.assoc]
  rw [← h]
  calc _ = 𝟙 _ ⊗≫ (braid Z Y ⊗ₘ 𝟙 X) ◁ ((hexSVar₁ Y Z X).hom ≫ (hexSVar₁ Y Z X).inv) ⊗≫
        (braidNat (braid Z Y) (𝟙 X)).hom ⊗≫ ((hexSVar₁ Z Y X).hom ≫ (hexSVar₁ Z Y X).inv) ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫
        𝟙 _ := by
          rw [Iso.hom_inv_id, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight]
          bicategory
    _ = _ := by
          bicategory

/-- **BRK-K′ᵐ (second chirality, right strand).** The letterwise mirror of CR's `braid_kill_through_yangBaxter_second_eq X Y Z` at the same arguments:
`breenFramedIsoMirrorR Z Y X` then `ν_{Y,Z}` under `− ⊗ X` equals `(breenFramedIsoMirrorR Y Z X)⁻¹` then `ν_{Y,Z}` under `X ⊗ −`, both to the frame
`a_{Y,Z,X} ⊙ (Y ⊗ b_{Z,X}) ⊙ a•_{Y,X,Z} ⊙ (b_{Y,X} ⊗ Z) ⊙ a_{X,Y,Z}` (the target of `hexSVar₁ Y Z X`). -/
theorem braid_killR_through_yangBaxter_second_eq (X Y Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid Y Z ⊗ₘ 𝟙 X) (breenFramedIsoMirrorR Z Y X) ≪⊗≫
      whiskerRightIso (whiskerRightEquivCounit (syllepsis Y Z) X) (assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) ≪⊗≫
      Iso.refl _ : (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≅
      assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) =
      (Iso.refl _ ≪⊗≫ whiskerRightIso (breenFramedIsoMirrorR Y Z X).symm (𝟙 X ⊗ₘ braid Z Y) ≪⊗≫
      whiskerLeftIso (assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) (whiskerLeftEquivCounit X (syllepsis Y Z)) ≪⊗≫
      Iso.refl _ : (braid Y Z ⊗ₘ 𝟙 X) ≫ assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≅
      assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, id_whiskerRight]
  rw [← cancel_epi ((braid Y Z ⊗ₘ 𝟙 X) ◁ (breenFramedIsoMirrorR Z Y X).inv)]
  simp only [whiskerLeft_inv_hom_assoc]
  rw [bfmR_inv_eq_RB X Y Z, bfmR_inv_eq_RB X Z Y]
  have hp := braidNat_counit_paste_snd_weak X (syllepsis Y Z)
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hp
  symm
  calc _ = 𝟙 _ ⊗≫ ((braid Y Z ⊗ₘ 𝟙 X) ≫ (braid Z Y ⊗ₘ 𝟙 X)) ◁ (hexSVar₁ Y Z X).inv ⊗≫
        (braid Y Z ⊗ₘ 𝟙 X) ◁ (braidNat (braid Z Y) (𝟙 X)).hom ⊗≫
        ((braid Y Z ⊗ₘ 𝟙 X) ◁ ((hexSVar₁ Z Y X).hom ≫ (hexSVar₁ Z Y X).inv)) ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫
        (braidNat (braid Y Z) (𝟙 X)).hom ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫
        ((hexSVar₁ Y Z X).hom ▷ ((𝟙 X ⊗ₘ braid Y Z) ≫ (𝟙 X ⊗ₘ braid Z Y)) ≫ (assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) ◁ (whiskerLeftEquivCounit X (syllepsis Y Z)).hom) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((braid Y Z ⊗ₘ 𝟙 X) ≫ (braid Z Y ⊗ₘ 𝟙 X)) ◁ (hexSVar₁ Y Z X).inv ⊗≫
          ((α_ (braid Y Z ⊗ₘ 𝟙 X) (braid Z Y ⊗ₘ 𝟙 X) (braid (Y ⊗ Z) X)).hom ≫ (braid Y Z ⊗ₘ 𝟙 X) ◁ (braidNat (braid Z Y) (𝟙 X)).hom ≫ (α_ (braid Y Z ⊗ₘ 𝟙 X) (braid (Z ⊗ Y) X) (𝟙 X ⊗ₘ braid Z Y)).inv ≫ (braidNat (braid Y Z) (𝟙 X)).hom ▷ (𝟙 X ⊗ₘ braid Z Y) ≫ (α_ (braid (Y ⊗ Z) X) (𝟙 X ⊗ₘ braid Y Z) (𝟙 X ⊗ₘ braid Z Y)).hom ≫ braid (Y ⊗ Z) X ◁ (whiskerLeftEquivCounit X (syllepsis Y Z)).hom) ⊗≫
          (hexSVar₁ Y Z X).hom ▷ 𝟙 (X ⊗ (Y ⊗ Z)) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, ← whisker_exchange]
          bicategory
    _ = 𝟙 _ ⊗≫ (((braid Y Z ⊗ₘ 𝟙 X) ≫ (braid Z Y ⊗ₘ 𝟙 X)) ◁ (hexSVar₁ Y Z X).inv ≫ (whiskerRightEquivCounit (syllepsis Y Z) X).hom ▷ braid (Y ⊗ Z) X) ⊗≫
          (hexSVar₁ Y Z X).hom ▷ 𝟙 (X ⊗ (Y ⊗ Z)) ⊗≫ 𝟙 _ := by
          rw [hp]
          bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (syllepsis Y Z) X).hom ▷ (assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) ⊗≫
          𝟙 ((Y ⊗ Z) ⊗ X) ◁ ((hexSVar₁ Y Z X).inv ≫ (hexSVar₁ Y Z X).hom) ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id, whiskerLeft_id]
          bicategory

end BraidedMonoidalBicategory
end Cattrace

