import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterR5

/-!
# BRK-Kᵐ: a kill transferred through a Yang–Baxter, right strand (equality of isomorphisms)

Generic brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02; CS's fit of 2026-12-02: the twin
at LA's argument list, beside the lower brick). The right-strand twin of LA's BRK-K (`braid_kill_through_yangBaxter_eq X Y Z`, BrickKillYangBaxter, md5
5f1e2ee2): on the mirrored crossing word (the letterwise image of `XY · XZ · YZ · YX`, framed by `a`/`a•` with the roles exchanged), the mirror chain's
Yang–Baxter cell `breenFramedIsoMirrorR Z Y X` then the kill `ν_{Y,X}` under `− ⊗ Z` (`whiskerRightEquivCounit (syllepsis Y X) Z`) equals
`(breenFramedIsoMirrorR Z X Y)⁻¹` then `ν_{Y,X}` under `Z ⊗ −` (`whiskerLeftEquivCounit Z (syllepsis Y X)`), the associator frames cancelled by the
mirrored unit cells. It is the letterwise mirror (BB's `cs/s3/gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS` and their variations `hexSVarFirst/Last ↔ hexRVarFirst/Last`, `hexRVar₁ ↔ hexSVar₁`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`) of LA's statement and of LA's proof
(regions R1–R5 as `BrickKillRYangBaxterR1–R5`; the core is the second-slot pseudonaturality `braidNat_counit_paste_weak`). As LA's, an equality of
ISOMORPHISMS: `.hom` is the kill through the Yang–Baxter, `.inv` the un-kill. Binder `[SyllepticMonoidalBicategoryStructWeak B]`; no axiom beyond the
pseudonaturality of `b`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **BRK-Kᵐ.** The mirror chain's Yang–Baxter cell `breenFramedIsoMirrorR Z Y X` then `ν_{Y,X}` (under `− ⊗ Z`) equals `(breenFramedIsoMirrorR Z X Y)⁻¹` then
`ν_{Y,X}` (under `Z ⊗ −`), both to `hexRTgt Z Y X`; the associator frames cancelled by the mirrored unit cells. The letterwise mirror of LA's
`braid_kill_through_yangBaxter_eq X Y Z` at the same arguments. -/
theorem braid_killR_through_yangBaxter_eq (X Y Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (breenFramedIsoMirrorR Z Y X) (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z)) (whiskerRightIso ((assocUnit X Y Z).symm) ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) (whiskerRightIso (whiskerRightEquivCounit (syllepsis Y X) Z) (assoc Y X Z)) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) (assocCounit Y X Z) ≪⊗≫
      Iso.refl _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≅
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) (breenFramedIsoMirrorR Z X Y).symm ≪⊗≫
      whiskerLeftIso (assoc Z Y X) (whiskerLeftIso (𝟙 Z ⊗ₘ braid Y X) (whiskerRightIso (assocCounit Z X Y) ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)))) ≪⊗≫
      whiskerLeftIso (assoc Z Y X) (whiskerRightIso (whiskerLeftEquivCounit Z (syllepsis Y X)) (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ≪⊗≫
      whiskerRightIso ((assocUnit Z Y X).symm) ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ≪⊗≫
      Iso.refl _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≅
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) := by
  ext
  calc _ = (𝟙 _ ⊗≫ (breenFramedIsoMirrorR Z Y X).hom ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ⊗≫
        ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫
        ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫
        ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫
        𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶
        (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = _ := braid_killR_yangBaxter_left_normal X Y Z
    _ = _ := by rw [braid_kill_core_snd]
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (breenFramedIsoMirrorR Z X Y).inv ⊗≫
          assoc Z Y X ◁ ((𝟙 Z ⊗ₘ braid Y X) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)))) ⊗≫
          assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫
          (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) := (braid_killR_yangBaxter_right_normal X Y Z).symm
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace

