import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocInv
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssoc

/-!
# Region 6f₄b₁ of the MIRROR mate identity: BRK-Aᵐ as an isomorphism, and the slide of a right strand across an associator in its blocks normal form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b1` (md5 bf114b50; Stage 3 M-half (A), CS's `P0_M_A_REGIONS.md`, Region6f4b). The mirror
node's strands slide from the right; the brick is BRK-Aᵐ (`braid_slideR_assocInv_eq_blocks X Y Z W`, BrickSlideRAssocInv): the slide
`braidNat (assocInv W Z Y) (𝟙 X)`, inverted and framed by the context letters, is the eleven faces of Stay's (3,1). Here:

* `slideRAssocInvBlocks X Y Z W`: the eleven faces as one isomorphism; `braidNatR_assocInv_framed_eq_blocks`: the framed inverted slide is it;
* `slideRAssocInvNF X Y Z W`: the slide itself written with the brick — the four unit pairs that create the context letters, `slideRAssocInvBlocks⁻¹` in
  that context, the four pairs removed; `braidNatR_assocInv_eq_NF : braidNat (assocInv W Z Y) (𝟙 X) = slideRAssocInvNF X Y Z W` (the unit pairs pass
  the slide by `whisker_exchange` and cancel: `slideRAssocInvConj`, eight moves `slideRAssocInvConj_m1–m8`).

Every declaration is generic in opaque letters and is the letterwise mirror of SU2's declaration at the same argument list (generator `BB/cs/s3/gen_region.py` on `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso₃₃ ↔ tensorRightIso₃₃`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`); where a unit pair is cancelled, `Iso.hom_inv_id` and `Iso.inv_hom_id` exchange.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideAssocBlocks` (lower module Region6f4b1). -/
def slideRAssocInvBlocks (X Y Z W : B) :
    (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X) (pentRev X W Z Y) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv Z Y X) (whiskerRightIso (hexS W (Z ⊗ Y) X) (assocInv (X ⊗ W) Z Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X) ≫ assocInv W X (Z ⊗ Y)) (whiskerRightIso (tensorIdRight (braid W X) Z Y).symm (assocInv (X ⊗ W) Z Y) ≪≫ assocInvNat (braid W X) (𝟙 Z) (𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ assocInv Z Y X) ≫ (𝟙 W ⊗ₘ braid (Z ⊗ Y) X)) (whiskerRightIso (pentRev W X Z Y).symm ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ W (hexS Z Y X)) (assocInv W (X ⊗ Z) Y ≫ (assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y)) (whiskerRightIso (assocInvNat (𝟙 W) (braid Z X) (𝟙 Y)) ((assocInv W X Z ⊗ₘ 𝟙 Y) ≫ ((braid W X ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerLeftIso ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 W ⊗ₘ assocInv Z X Y) ≫ assocInv W (Z ⊗ X) Y) (tensorRightIso₃₃ (hexS W Z X) Y).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) (whiskerRightIso (pentRev W Z X Y) ((braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 W) (𝟙 Z) (braid Y X) ≪≫ whiskerLeftIso (assocInv W Z (Y ⊗ X)) (tensorIdLeft W Z (braid Y X))) (assocInv (W ⊗ Z) X Y ≫ (braid (W ⊗ Z) X ⊗ₘ 𝟙 Y) ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerLeftIso (assocInv W Z (Y ⊗ X)) (whiskerRightIso (hexS (W ⊗ Z) Y X).symm (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    whiskerRightIso (pentRev W Z Y X).symm (braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `braidNat_assoc_framed_eq_blocks` (lower module Region6f4b1). -/
theorem braidNatR_assocInv_framed_eq_blocks (X Y Z W : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 W ⊗ₘ assocInv Z Y X) (whiskerLeftIso (assocInv W (Z ⊗ Y) X) (whiskerRightIso (braidNat (assocInv W Z Y) (𝟙 X)).symm (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)))) ≪⊗≫
      Iso.refl _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≅
      (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) =
      slideRAssocInvBlocks X Y Z W := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv Z Y X) ◁ assocInv W (Z ⊗ Y) X ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y))) ⊗≫
        𝟙 _ : (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ⟶
        (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y)) := by
        bicategory
    _ = _ := braid_slideR_assocInv_eq_blocks X Y Z W
    _ = _ := by
        simp only [slideRAssocInvBlocks, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
        bicategory

/-! ### The slide conjugated by the four unit pairs of its context letters: eight moves -/

/-- The letterwise mirror of `slideAssocConj_m1` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m1 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((_ ◁ (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ≫ (braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y) ▷ _) ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
          (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
          (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ (((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y) ▷ _ ≫ _ ◁ (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom) ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
          (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
          (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
          (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
          (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
          𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The letterwise mirror of `slideAssocConj_m2` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m2 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ (((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ≫ (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv) ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The letterwise mirror of `slideAssocConj_m3` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m3 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((_ ◁ (assocCounit X (W ⊗ Z) Y).inv ≫ (braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ _)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
          (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ (((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ _ ≫ _ ◁ (assocCounit X (W ⊗ Z) Y).inv)) ⊗≫
          (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
          (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
          (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
          𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The letterwise mirror of `slideAssocConj_m4` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m4 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ (((assocCounit X (W ⊗ Z) Y).inv ≫ (assocCounit X (W ⊗ Z) Y).hom)) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The letterwise mirror of `slideAssocConj_m5` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m5 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ (((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X) ▷ _ ≫ _ ◁ (braidNat (assocInv W Z Y) (𝟙 X)).hom)) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (assoc W (Z ⊗ Y) X) ◁ ((_ ◁ (braidNat (assocInv W Z Y) (𝟙 X)).hom ≫ (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X) ▷ _)) ⊗≫
          (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
          (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
          𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The letterwise mirror of `slideAssocConj_m6` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m6 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ (((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ≫ (whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom) ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The letterwise mirror of `slideAssocConj_m7` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m7 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (braidNat (assocInv W Z Y) (𝟙 X)).hom ⊗≫ (assocUnit W (Z ⊗ Y) X).hom ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        ((assocUnit W (Z ⊗ Y) X).hom ▷ _ ≫ _ ◁ (braidNat (assocInv W Z Y) (𝟙 X)).hom) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (_ ◁ (braidNat (assocInv W Z Y) (𝟙 X)).hom ≫ (assocUnit W (Z ⊗ Y) X).hom ▷ _) ⊗≫
          (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
          𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The letterwise mirror of `slideAssocConj_m8` (lower module Region6f4b1). -/
theorem slideRAssocInvConj_m8 (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (braidNat (assocInv W Z Y) (𝟙 X)).hom ⊗≫ (assocUnit W (Z ⊗ Y) X).hom ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (braidNat (assocInv W Z Y) (𝟙 X)).hom ⊗≫ 𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (braidNat (assocInv W Z Y) (𝟙 X)).hom ⊗≫ ((assocUnit W (Z ⊗ Y) X).hom ≫ (assocUnit W (Z ⊗ Y) X).inv) ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The letterwise mirror of `slideAssocConj` (lower module Region6f4b1). -/
theorem slideRAssocInvConj (X Y Z W : B) :
    𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
      (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
      (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
      𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) =
      𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
      (braidNat (assocInv W Z Y) (𝟙 X)).hom ⊗≫ 𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) :=
  (slideRAssocInvConj_m1 X Y Z W) |>.trans (slideRAssocInvConj_m2 X Y Z W) |>.trans (slideRAssocInvConj_m3 X Y Z W) |>.trans (slideRAssocInvConj_m4 X Y Z W) |>.trans (slideRAssocInvConj_m5 X Y Z W) |>.trans (slideRAssocInvConj_m6 X Y Z W) |>.trans (slideRAssocInvConj_m7 X Y Z W) |>.trans (slideRAssocInvConj_m8 X Y Z W)

/-- The letterwise mirror of `slideAssocNF` (lower module Region6f4b1). -/
def slideRAssocInvNF (X Y Z W : B) :
    (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≅
      braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocUnit W (Z ⊗ Y) X)) ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).symm) (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ((assocCounit X (W ⊗ Z) Y).symm) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X W Z).symm) Y) (assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X)) (whiskerRightIso ((slideRAssocInvBlocks X Y Z W).symm) ((assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).symm) (assoc X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ((assocCounit X (W ⊗ Z) Y)) ≪⊗≫
    whiskerLeftIso (assoc W (Z ⊗ Y) X) (whiskerRightIso ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm))) (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ≪⊗≫
    whiskerRightIso (((assocUnit W (Z ⊗ Y) X)).symm) (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `braidNat_assoc_eq_NF` (lower module Region6f4b1). -/
theorem braidNatR_assocInv_eq_NF (X Y Z W : B) :
    braidNat (assocInv W Z Y) (𝟙 X) = slideRAssocInvNF X Y Z W := by
  unfold slideRAssocInvNF
  rw [← braidNatR_assocInv_framed_eq_blocks]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  symm
  calc _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assocUnit W (Z ⊗ Y) X).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).inv ▷ (assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ◁ ((assocCounit X (W ⊗ Z) Y).inv) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).hom ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X) ◁ ((braidNat (assocInv W Z Y) (𝟙 X)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ (assoc X W Z ⊗ₘ 𝟙 Y) ≫ assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y) ≫ assocInv X (W ⊗ Z) Y) ◁ ((whiskerRightEquivUnit ((assocCounit X W Z).symm) Y).inv ▷ (assoc X (W ⊗ Z) Y)) ⊗≫
        (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ assocInv Z Y X) ≫ assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((assocCounit X (W ⊗ Z) Y).hom) ⊗≫
        (assoc W (Z ⊗ Y) X) ◁ ((whiskerLeftEquivCounit W ((assocUnit Z Y X).symm)).hom ▷ (assocInv W (Z ⊗ Y) X ≫ braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y))) ⊗≫
        (assocUnit W (Z ⊗ Y) X).inv ▷ (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ⊗≫
        𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := by bicategory
    _ = 𝟙 ((assocInv W Z Y ⊗ₘ 𝟙 X) ≫ braid ((W ⊗ Z) ⊗ Y) X) ⊗≫
          (braidNat (assocInv W Z Y) (𝟙 X)).hom ⊗≫ 𝟙 (braid (W ⊗ (Z ⊗ Y)) X ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) := slideRAssocInvConj X Y Z W
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

