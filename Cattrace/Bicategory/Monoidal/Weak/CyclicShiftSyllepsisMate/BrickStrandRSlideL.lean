import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideLF
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT20b

/-!
# The slide identity of type L of a right strand: a strand with open block passes `T ⊗ b_{Q,P}`

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideR` (md5 640f27a1): the letter slide `braidNat` of the right strand `X` across `T ⊗ b_{Q,P}` moves the CLOSED block crossing across the letter; between the two
generic openings of the block (`strandRBlockOpenR`, BrickStrandRSlideCells) it is the slide cell `strandRSlideWhiskerLeft X P Q T`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideWhiskerRight_eq` (BrickStrandSlideR), at the same arguments. -/
theorem strandRSlideWhiskerLeft_eq (X P Q T : B) :
    strandRSlideWhiskerLeft X P Q T = Iso.refl _ ≪⊗≫
      whiskerLeftIso ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) (strandRBlockOpenR X Q P T).symm ≪⊗≫
      braidNat (𝟙 T ⊗ₘ braid Q P) (𝟙 X) ≪⊗≫ whiskerRightIso (strandRBlockOpenR X P Q T) (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)) ≪⊗≫
      Iso.refl _ := by
  rw [← strandRSlideLFlat_eq, braidNatR_whiskerLeft_eq_free, slideRWhiskerLeftFree_breen]
  unfold strandRSlideLFlat strandRBlockOpenR slideRWhiskerLeftFreeBreen slideRWhiskerLeftHexSBreen
  rw [whiskerNatLeft_braidNatFstViaBreenR_eq]
  unfold hexSVar₁ hexSVarFirst hexSVar₁TensorLeft varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

