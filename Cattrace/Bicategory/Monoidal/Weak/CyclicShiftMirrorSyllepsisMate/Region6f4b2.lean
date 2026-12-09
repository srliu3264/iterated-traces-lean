import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b1

/-!
# Region 6f₄b₂ of the MIRROR mate identity: the slide of a right strand across `a` in its blocks normal form (BRK-A′ᵐ as an iso)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b2` (md5 1ddc9ffe). BRK-A′ᵐ (`braid_slideR_assoc_eq_mate`, BrickSlideRAssoc) as an
isomorphism: `slideRAssocMate X Y Z W`, `braidNatR_assoc_eq_mate_iso : braidNat (assoc W Z Y) (𝟙 X) = slideRAssocMate X Y Z W`; and the blocks normal
form of that slide, `slideRAssocNF X Y Z W` (the mate dressing with the inverted `a•`-slide written as `slideRAssocInvNF⁻¹`),
`braidNatR_assoc_eq_NF`.

Every declaration is generic in opaque letters and is the letterwise mirror of SU2's declaration at the same argument list (generator `BB/cs/s3/gen_region.py` on `gm.py`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`, `pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso₃₃ ↔ tensorRightIso₃₃`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`); where a unit pair is cancelled, `Iso.hom_inv_id` and `Iso.inv_hom_id` exchange.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `slideAssocInvMate` (lower module Region6f4b2). -/
def slideRAssocMate (X Y Z W : B) :
    (assoc W Z Y ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc W Z Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X) (whiskerLeftEquivUnit X ((assocCounit W Z Y).symm)) ≪⊗≫
    whiskerLeftIso (assoc W Z Y ⊗ₘ 𝟙 X) (whiskerRightIso (braidNat (assocInv W Z Y) (𝟙 X)).symm (𝟙 X ⊗ₘ assoc W Z Y)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X) (braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc W Z Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `braidNat_assocInv_eq_mate_iso` (lower module Region6f4b2). -/
theorem braidNatR_assoc_eq_mate_iso (X Y Z W : B) :
    braidNat (assoc W Z Y) (𝟙 X) = slideRAssocMate X Y Z W := by
  ext
  rw [braid_slideR_assoc_eq_mate]
  simp only [slideRAssocMate, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The letterwise mirror of `slideAssocInvNF` (lower module Region6f4b2). -/
def slideRAssocNF (X Y Z W : B) :
    (assoc W Z Y ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X ≅
      braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc W Z Y) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assoc W Z Y ⊗ₘ 𝟙 X) ≫ braid (W ⊗ (Z ⊗ Y)) X) (whiskerLeftEquivUnit X ((assocCounit W Z Y).symm)) ≪⊗≫
    whiskerLeftIso (assoc W Z Y ⊗ₘ 𝟙 X) (whiskerRightIso (slideRAssocInvNF X Y Z W).symm (𝟙 X ⊗ₘ assoc W Z Y)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit ((assocUnit W Z Y).symm) X) (braid ((W ⊗ Z) ⊗ Y) X ≫ (𝟙 X ⊗ₘ assoc W Z Y)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `braidNat_assocInv_eq_NF` (lower module Region6f4b2). -/
theorem braidNatR_assoc_eq_NF (X Y Z W : B) :
    braidNat (assoc W Z Y) (𝟙 X) = slideRAssocNF X Y Z W := by
  rw [braidNatR_assoc_eq_mate_iso]
  unfold slideRAssocMate slideRAssocNF
  rw [braidNatR_assocInv_eq_NF]

end BraidedMonoidalBicategory
end Cattrace

