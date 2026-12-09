import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideLM4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells

/-!
# The slide identity of type L of a right strand: the flat chain and its normal form `strandRSlideWhiskerLeft`

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideRF` (md5 c3e8d98d): the closing of the block, the right strand's Breen slide across `T ⊗ b_{Q,P}` and the opening of the block as a flat chain
`strandRSlideLFlat`; `strandRSlideLFlat_hom_eq` (the move chain) and `strandRSlideLFlat_eq : strandRSlideLFlat = strandRSlideWhiskerLeft X P Q T`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideRFlat` (BrickStrandSlideRF), at the same arguments. -/
def strandRSlideLFlat (X P Q T : B) :
    ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) (whiskerRightIso ((tensorLeftIso₃₃ T (hexS P Q X)).symm) ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) (whiskerRightIso ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm))) ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) (whiskerRightIso ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).symm) (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) (whiskerRightIso ((hexS T (P ⊗ Q) X).symm) (assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit T (P ⊗ Q) X)).symm) (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ((assocCounit X T (P ⊗ Q))) ≪⊗≫
    whiskerRightIso ((assocUnit T (Q ⊗ P) X)) (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ((assocCounit X T (P ⊗ Q)).symm) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).symm) (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) (whiskerRightIso (hexS T (P ⊗ Q) X) (assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) (whiskerRightIso (whiskerLeftEquivUnit T ((assocCounit X P Q).symm)) (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) (whiskerRightIso ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).symm) ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) (whiskerRightIso (tensorLeftIso₃₃ T (hexS P Q X)) ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso (tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm) (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) (whiskerRightIso ((tensorLeftIso₃₃ T (hexS Q P X)).symm) ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm))) ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) (whiskerRightIso ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).symm) ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) (whiskerRightIso (assocInvNat (𝟙 T) (𝟙 X) (braid Q P)) ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso (whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)) (assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso ((hexS T (Q ⊗ P) X).symm) (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) (whiskerRightIso ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).symm) (assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ((assocCounit X T (P ⊗ Q))) ≪⊗≫
    whiskerRightIso (((assocUnit T (Q ⊗ P) X)).symm) (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ≪⊗≫
    whiskerLeftIso (braid (T ⊗ (Q ⊗ P)) X) (whiskerRightIso ((assocCounit X T (Q ⊗ P)).symm) ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ≪⊗≫
    whiskerRightIso ((assocUnit T (Q ⊗ P) X)) (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso (hexS T (Q ⊗ P) X) (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) (whiskerRightIso (whiskerLeftEquivUnit T ((assocCounit X Q P).symm)) (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).symm) ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) (whiskerRightIso (tensorLeftIso₃₃ T (hexS Q P X)) ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideRFlat_hom_eq` (BrickStrandSlideRF), at the same arguments. -/
theorem strandRSlideLFlat_hom_eq (X P Q T : B) :
    𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (P ⊗ Q) X).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).inv) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
      (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) =
      𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdLeft T X (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((braidInterchange T Q X P).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdLeft X T (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid Q P)).hom) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) :=
  (strandRSlideLFlat_moves₁ X P Q T).trans ((strandRSlideLFlat_moves₂ X P Q T).trans ((strandRSlideLFlat_moves₃ X P Q T).trans ((strandRSlideLFlat_moves₄ X P Q T).trans ((strandRSlideLFlat_moves₅ X P Q T).trans ((strandRSlideLFlat_moves₆ X P Q T).trans ((strandRSlideLFlat_moves₇ X P Q T).trans ((strandRSlideLFlat_moves₈ X P Q T))))))))

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `strandSlideRFlat_eq` (BrickStrandSlideRF), at the same arguments. -/
theorem strandRSlideLFlat_eq (X P Q T : B) :
    strandRSlideLFlat X P Q T = strandRSlideWhiskerLeft X P Q T := by
  unfold strandRSlideLFlat strandRSlideWhiskerLeft
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).inv ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).inv ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X) ◁ ((hexS T (P ⊗ Q) X).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X)) ◁ ((assocUnit T (P ⊗ Q) X).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
        (assocUnit T (Q ⊗ P) X).hom ▷ (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ braid (T ⊗ (P ⊗ Q)) X) ◁ ((assocCounit X T (P ⊗ Q)).inv) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((assocInvNat (𝟙 T) (braid Q P) (𝟙 X)).inv ▷ (braid (T ⊗ (P ⊗ Q)) X ≫ assocInv X T (P ⊗ Q) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((hexS T (P ⊗ Q) X).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ braid (P ⊗ Q) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X P Q).symm)).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X))) ◁ ((whiskerLeftEquivCounit T ((assocUnit P Q X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (P ⊗ Q) X) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ (braid Q P ⊗ₘ 𝟙 X)) ≫ (𝟙 T ⊗ₘ assoc P Q X)) ◁ ((tensorLeftIso₃₃ T (hexS P Q X)).hom ▷ ((𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).inv ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).hom ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).inv ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerNatRight (braidNat (𝟙 T) (𝟙 X)) (braid Q P)).hom ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).inv ▷ (((𝟙 X ⊗ₘ 𝟙 T) ⊗ₘ braid Q P) ≫ assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocInvNat (𝟙 X) (𝟙 T) (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ assocInv T (Q ⊗ P) X ≫ braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ◁ ((assocCounit X T (P ⊗ Q)).hom) ⊗≫
        (assocUnit T (Q ⊗ P) X).inv ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
        (braid (T ⊗ (Q ⊗ P)) X) ◁ ((assocCounit X T (Q ⊗ P)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assocUnit T (Q ⊗ P) X).hom ▷ (braid (T ⊗ (Q ⊗ P)) X ≫ assocInv X T (Q ⊗ P) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((hexS T (Q ⊗ P) X).hom ▷ (assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ braid (Q ⊗ P) X)) ◁ ((whiskerLeftEquivUnit T ((assocCounit X Q P).symm)).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((whiskerLeftEquivCounit T ((assocUnit Q P X).symm)).inv ▷ ((𝟙 T ⊗ₘ braid (Q ⊗ P) X) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) ◁ ((tensorLeftIso₃₃ T (hexS Q P X)).hom ▷ ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := by bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdLeft T X (braid Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((braidInterchange T Q X P).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((tensorIdLeft X T (braid Q P)).inv ▷ (assoc X T (P ⊗ Q))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid Q P)).hom) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P))) := strandRSlideLFlat_hom_eq X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

