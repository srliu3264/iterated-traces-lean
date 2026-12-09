import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxter
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterSecond

/-!
# BRK-KK₂ᵐ: two kills through two Yang–Baxters on three strands, right strand

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickDoubleKillYangBaxter` (md5 acf3ff0d): three opaque strands `X Y Z`; on the letterwise image of the crossing word `XY · XZ · ZX · YX · YZ` the two kills pass the two Yang–Baxter
cells of the mirror chain (`breenFramedIsoMirrorR`): `braid_double_killR_through_yangBaxter_eq`, an equality of isomorphisms, from BRK-Kᵐ at
`(X, Y, Z)`, BRK-K′ᵐ at `(Y, Z, X)` and one exchange.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`braid_double_kill… ↦ braid_double_killR…`, `…_tensorRight ↦ …_tensorLeft`; the two bricks inside are BRK-Kᵐ and BRK-K′ᵐ (BrickKillRYangBaxter, BrickKillRYangBaxterSecond)).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The letterwise mirror of `braid_double_kill_through_yangBaxter_eq` (BrickDoubleKillYangBaxter), at the same arguments. -/
theorem braid_double_killR_through_yangBaxter_eq (X Y Z : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) (breenFramedIsoMirrorR X Z Y).symm ≪⊗≫
      whiskerRightIso (breenFramedIsoMirrorR Z Y X) (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z)) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z)) (whiskerRightIso ((assocUnit X Y Z).symm) ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z))) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) (whiskerRightIso (whiskerRightEquivCounit (syllepsis Y X) Z) (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z))) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) (whiskerRightIso (assocCounit Y X Z) (𝟙 Y ⊗ₘ braid X Z)) ≪⊗≫
      whiskerLeftIso ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) (whiskerLeftEquivCounit Y (syllepsis Z X)) ≪⊗≫
      Iso.refl _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≅
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) = (Iso.refl _ ≪⊗≫
      whiskerLeftIso (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) (whiskerRightIso (whiskerRightEquivCounit (syllepsis Z X) Y) (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X)) ≪⊗≫
      whiskerLeftIso (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) (whiskerRightIso (assocCounit Z X Y) ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X)) ≪⊗≫
      whiskerLeftIso (assoc Z Y X) (whiskerRightIso (whiskerLeftEquivCounit Z (syllepsis Y X)) (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X)) ≪⊗≫
      whiskerRightIso ((assocUnit Z Y X).symm) ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ≪⊗≫
      Iso.refl _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≅
      (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by
  have hK : (𝟙 _ ⊗≫ (breenFramedIsoMirrorR Z Y X).hom ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ⊗≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (breenFramedIsoMirrorR Z X Y).inv ⊗≫ assoc Z Y X ◁ ((𝟙 Z ⊗ₘ braid Y X) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)))) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫ (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) := by
    have h := congrArg Iso.hom (braid_killR_through_yangBaxter_eq X Y Z)
    calc _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = _ := h
      _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
  have hK' : (𝟙 _ ⊗≫ (braid Z X ⊗ₘ 𝟙 Y) ◁ (breenFramedIsoMirrorR X Z Y).hom ⊗≫ (whiskerRightEquivCounit (syllepsis Z X) Y).hom ▷ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫ 𝟙 _ : (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ⟶ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) = (𝟙 _ ⊗≫ (breenFramedIsoMirrorR Z X Y).inv ▷ (𝟙 Y ⊗ₘ braid X Z) ⊗≫ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom ⊗≫ 𝟙 _ : (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ⟶ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by
    have h := congrArg Iso.hom (braid_killR_through_yangBaxter_second_eq Y Z X)
    calc _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
      _ = _ := h
      _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
  have ex := whisker_exchange (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ assocInv Z Y X) ⊗≫ (assocUnit Z Y X).inv ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ⟶ 𝟙 ((Z ⊗ Y) ⊗ X)) (((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom)
  ext
  calc _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ (breenFramedIsoMirrorR X Z Y).inv ⊗≫
        (𝟙 _ ⊗≫ (breenFramedIsoMirrorR Z Y X).hom ▷ (assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ⊗≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z)) ◁ ((assocUnit X Y Z).inv ▷ ((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z)) ⊗≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z) ◁ ((whiskerRightEquivCounit (syllepsis Y X) Z).hom ▷ assoc Y X Z) ⊗≫ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ◁ (assocCounit Y X Z).hom ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ▷ (𝟙 Y ⊗ₘ braid X Z) ⊗≫
        ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom ⊗≫
        𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
        (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ (breenFramedIsoMirrorR X Z Y).inv ⊗≫
          (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (breenFramedIsoMirrorR Z X Y).inv ⊗≫ assoc Z Y X ◁ ((𝟙 Z ⊗ₘ braid Y X) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)))) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ (assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X))) ⊗≫ (assocUnit Z Y X).inv ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ⟶ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X)) ▷ (𝟙 Y ⊗ₘ braid X Z) ⊗≫
          ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by rw [hK]
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ (breenFramedIsoMirrorR X Z Y).inv ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((breenFramedIsoMirrorR Z X Y).inv ▷ (𝟙 Y ⊗ₘ braid X Z)) ⊗≫
          ((𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ assocInv Z Y X) ⊗≫ (assocUnit Z Y X).inv ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ⟶ 𝟙 ((Z ⊗ Y) ⊗ X)) ▷ _ ≫ _ ◁ (((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom)) ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by bicategory
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ (breenFramedIsoMirrorR X Z Y).inv ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((breenFramedIsoMirrorR Z X Y).inv ▷ (𝟙 Y ⊗ₘ braid X Z)) ⊗≫
          (_ ◁ (((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom) ≫ (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ assocInv Z Y X) ⊗≫ (assocUnit Z Y X).inv ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ⟶ 𝟙 ((Z ⊗ Y) ⊗ X)) ▷ _) ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by rw [← ex]
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ (breenFramedIsoMirrorR X Z Y).inv ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (𝟙 _ ⊗≫ (breenFramedIsoMirrorR Z X Y).inv ▷ (𝟙 Y ⊗ₘ braid X Z) ⊗≫ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ◁ (whiskerLeftEquivCounit Y (syllepsis Z X)).hom ⊗≫ 𝟙 _ : (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ⟶ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫
          (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ assocInv Z Y X) ⊗≫ (assocUnit Z Y X).inv ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ⟶ 𝟙 ((Z ⊗ Y) ⊗ X)) ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by bicategory
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ (breenFramedIsoMirrorR X Z Y).inv ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ (𝟙 _ ⊗≫ (braid Z X ⊗ₘ 𝟙 Y) ◁ (breenFramedIsoMirrorR X Z Y).hom ⊗≫ (whiskerRightEquivCounit (syllepsis Z X) Y).hom ▷ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫ 𝟙 _ : (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y) ≫ assocInv X Y Z ≫ (braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z ≫ (𝟙 Y ⊗ₘ braid X Z) ⟶ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫
          (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ assocInv Z Y X) ⊗≫ (assocUnit Z Y X).inv ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ⟶ 𝟙 ((Z ⊗ Y) ⊗ X)) ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by rw [← hK']
    _ = (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y)) ◁ ((breenFramedIsoMirrorR X Z Y).inv ≫ (breenFramedIsoMirrorR X Z Y).hom) ⊗≫
          (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y) ◁ ((whiskerRightEquivCounit (syllepsis Z X) Y).hom ▷ (assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X)) ⊗≫
          (𝟙 _ ⊗≫ (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X)) ◁ ((assocCounit Z X Y).hom ▷ ((𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X)) ⊗≫ assoc Z Y X ◁ ((whiskerLeftEquivCounit Z (syllepsis Y X)).hom ▷ assocInv Z Y X) ⊗≫ (assocUnit Z Y X).inv ⊗≫ 𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ⟶ 𝟙 ((Z ⊗ Y) ⊗ X)) ▷ ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) ⊗≫
          𝟙 _ : assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ (braid X Z ⊗ₘ 𝟙 Y) ≫ assoc Z X Y ≫ (𝟙 Z ⊗ₘ braid X Y) ≫ assocInv Z Y X ≫ (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ⟶
          (braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X) := by bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

end BraidedMonoidalBicategory
end Cattrace

