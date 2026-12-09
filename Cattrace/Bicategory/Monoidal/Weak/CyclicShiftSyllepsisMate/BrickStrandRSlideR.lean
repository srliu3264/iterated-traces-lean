import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideRF
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20b

/-!
# The slide identity of type R of a right strand: a strand with open block passes `b_{Q,P} ⊗ T`

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideL` (md5 4daffe71): the letter slide `braidNat` of the right strand `X` across `b_{Q,P} ⊗ T` moves the CLOSED block crossing across the letter; between the two
generic openings of the block (`strandRBlockOpenL`, BrickStrandRSlideCells) it is the slide cell `strandRSlideWhiskerRight X T P Q`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideWhiskerLeft_eq` (BrickStrandSlideL), at the same arguments. -/
theorem strandRSlideWhiskerRight_eq (X T P Q : B) :
    strandRSlideWhiskerRight X T P Q = Iso.refl _ ≪⊗≫
      whiskerLeftIso ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) (strandRBlockOpenL X T Q P).symm ≪⊗≫
      braidNat (braid Q P ⊗ₘ 𝟙 T) (𝟙 X) ≪⊗≫ whiskerRightIso (strandRBlockOpenL X T P Q) (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)) ≪⊗≫
      Iso.refl _ := by
  rw [← strandRSlideRFlat_eq, braidNatR_whiskerRight_eq_free, slideRWhiskerRightFree_breen]
  unfold strandRSlideRFlat strandRBlockOpenL slideRWhiskerRightFreeBreen slideRWhiskerRightHexSBreen
  rw [whiskerNatRight_braidNatFstViaBreenR_eq]
  unfold hexSVar₁ hexSVarFirst hexSVar₁TensorRight varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

