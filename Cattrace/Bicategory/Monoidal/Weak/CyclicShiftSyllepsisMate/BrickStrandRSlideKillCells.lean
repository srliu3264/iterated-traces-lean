import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells

/-!
# The kill window on a type-L slide of a right strand: the two forms (definitions)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of CS's `BrickStrandSlideKillCells` (md5 582235fd): the open words `strandROpenR X P Q T`, `strandROpenL X P Q T` (abbrevs) and the two cells `strandRSlideNWinLeft X P Q T` (the slide
`strandRSlideWhiskerLeft X P Q T`, then the kill behind the block) and `strandRSlideNWinRight X P Q T` (BRK-N's other far move first, the kill
inside the block). Definitions only.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`; `strandOpenL/R ↦ strandROpenR/L`, `strandSlideNWinLeft/Right ↦ strandRSlideNWinRight/Left`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandOpenL` (BrickStrandSlideKillCells), at the same arguments. -/
abbrev strandROpenR (X P Q T : B) :
    (T ⊗ (Q ⊗ P)) ⊗ X ⟶ X ⊗ (T ⊗ (Q ⊗ P)) :=
  assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)

/-- The letterwise mirror of `strandOpenR` (BrickStrandSlideKillCells), at the same arguments. -/
abbrev strandROpenL (X P Q T : B) :
    ((T ⊗ Q) ⊗ P) ⊗ X ⟶ X ⊗ ((T ⊗ Q) ⊗ P) :=
  assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P

/-- The letterwise mirror of `strandSlideNWinRight` (BrickStrandSlideKillCells), at the same arguments. -/
def strandRSlideNWinLeft (X P Q T : B) :
    ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ strandROpenR X Q P T ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≅
      strandROpenR X P Q T :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (strandRSlideWhiskerLeft X P Q T) ((𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) (whiskerRightIso ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).symm) ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) (whiskerLeftEquivCounit X (whiskerLeftEquivCounit T (syllepsis Q P))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideNWinLeft` (BrickStrandSlideKillCells), at the same arguments. -/
def strandRSlideNWinRight (X P Q T : B) :
    ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ strandROpenR X Q P T ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≅
      strandROpenR X P Q T :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) (whiskerRightIso ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).symm) ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) (whiskerRightIso (tensorIdLeft X T (braid P Q)) (assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q)) (whiskerRightIso ((braidInterchange T P X Q)) (assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q)) (whiskerRightIso ((tensorIdLeft T X (braid P Q)).symm) ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q)) (whiskerRightIso ((assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).symm) ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 T) (braid Q P) (𝟙 X)) ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso (tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm) ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) (whiskerRightIso (whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))) (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

