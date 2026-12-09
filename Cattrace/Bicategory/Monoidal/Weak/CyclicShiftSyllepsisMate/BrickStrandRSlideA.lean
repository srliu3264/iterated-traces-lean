import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRAssocFree
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAi
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideAMate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t

/-!
# The slide identity of type A of a right strand: a strand with open block passes `a_{T,Q,P}`

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA (statement) and KT (proof)'s `BrickStrandSlideAi` (md5 7568489c): `strandRSlideAssoc_eq`: the letter slide `braidNat (assoc T Q P) (𝟙 X)` between the two generic openings of the block is the slide cell
`strandRSlideAssoc X P Q T` — from the identity of type A′ (`strandRSlideAssocInv_eq`, BrickStrandRSlideAi), the mate identity
`strandRSlideAssoc_eq_vmate` (BrickStrandRSlideAMate) and BRK-A′ᵐ in its mate form (`braidNat_inv_eq_vmate_snd_weak`, mirror Region5t, at the
equivalence `a• ⊣ a` with the landed triangle `assocUnit_assocCounit_left_mirror`).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideAssocInv_eq` (BrickStrandSlideAi), at the same arguments. -/
theorem strandRSlideAssoc_eq (X P Q T : B) :
    strandRSlideAssoc X P Q T = Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc T Q P ⊗ₘ 𝟙 X) (strandRBlockOpenR X P Q T).symm ≪⊗≫
      braidNat (assoc T Q P) (𝟙 X) ≪⊗≫ whiskerRightIso (strandRBlockOpenL X P Q T) (𝟙 X ⊗ₘ assoc T Q P) ≪⊗≫
      Iso.refl _ := by
  have hA : (strandRSlideAssocInv X P Q T ≪⊗≫ Iso.refl _ : (assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅ (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) = whiskerLeftIso (assocInv T Q P ⊗ₘ 𝟙 X) (strandRBlockOpenL X P Q T).symm ≪≫ braidNat (assocInv T Q P) (𝟙 X) ≪≫ whiskerRightIso (strandRBlockOpenR X P Q T) (𝟙 X ⊗ₘ assocInv T Q P) := by
    rw [strandRSlideAssocInv_eq X P Q T]
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  rw [strandRSlideAssoc_eq_vmate, hA, vmate_whiskerLeftIso_trans, vmate_trans_whiskerRightIso, ← braidNat_inv_eq_vmate_snd_weak X ((assocCounit T Q P).symm) ((assocUnit T Q P).symm) (assocUnit_assocCounit_left_mirror P Q T)]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.symm_inv]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

