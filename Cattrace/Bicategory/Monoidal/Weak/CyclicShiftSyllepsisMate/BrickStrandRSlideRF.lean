import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideRM4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR3

/-!
# The slide identity of type R of a right strand: the flat chain and its normal form `strandRSlideWhiskerRight`

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideLF` (md5 9566e9e3): the closing of the block, the right strand's Breen slide across `b_{Q,P} ⊗ T` and the opening of the block as a flat chain
`strandRSlideRFlat`; `strandRSlideRFlat_hom_eq` (the move chain) and `strandRSlideRFlat_eq : strandRSlideRFlat = strandRSlideWhiskerRight X T P Q`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideLFlat` (BrickStrandSlideLF), at the same arguments. -/
def strandRSlideRFlat (X T P Q : B) :
    ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≅
      assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) (whiskerRightIso ((tensorRightIso₃₃ (hexS P Q X) T).symm) ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) (whiskerRightIso ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T)) ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).symm) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) (whiskerRightIso ((hexS (P ⊗ Q) T X).symm) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) (whiskerRightIso (((assocUnit (P ⊗ Q) T X)).symm) (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ((assocCounit X (P ⊗ Q) T)) ≪⊗≫
    whiskerRightIso ((assocUnit (Q ⊗ P) T X)) (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ((assocCounit X (P ⊗ Q) T).symm) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X) (whiskerRightIso ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).symm) (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (braid Q P ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X))) (whiskerRightIso (hexS (P ⊗ Q) T X) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X) (whiskerRightIso (whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))) (assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) (whiskerRightIso (assocInvNat (braid Q P) (𝟙 X) (𝟙 T)) ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X P Q).symm) T) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T)) (whiskerRightIso ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).symm) ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T)) (whiskerRightIso (tensorRightIso₃₃ (hexS P Q X) T) ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X).symm T) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) (whiskerRightIso ((tensorRightIso₃₃ (hexS Q P X) T).symm) ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) (whiskerRightIso ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T)) ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) (whiskerRightIso ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).symm) (((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X) (whiskerRightIso ((hexS (Q ⊗ P) T X).symm) (((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ braid ((Q ⊗ P) ⊗ T) X) (whiskerRightIso ((assocInvNat (𝟙 X) (braid Q P) (𝟙 T)).symm) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ braid ((Q ⊗ P) ⊗ T) X ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ((assocCounit X (P ⊗ Q) T)) ≪⊗≫
    whiskerRightIso (((assocUnit (Q ⊗ P) T X)).symm) (braid ((Q ⊗ P) ⊗ T) X ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ≪⊗≫
    whiskerLeftIso (braid ((Q ⊗ P) ⊗ T) X) (whiskerRightIso ((assocCounit X (Q ⊗ P) T).symm) ((𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ≪⊗≫
    whiskerRightIso ((assocUnit (Q ⊗ P) T X)) (braid ((Q ⊗ P) ⊗ T) X ≫ assocInv X (Q ⊗ P) T ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X) (whiskerRightIso (hexS (Q ⊗ P) T X) (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) (whiskerRightIso (whiskerRightEquivUnit ((assocCounit X Q P).symm) T) (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) (whiskerRightIso ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).symm) ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) (whiskerRightIso (tensorRightIso₃₃ (hexS Q P X) T) ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideLFlat_hom_eq` (BrickStrandSlideLF), at the same arguments. -/
theorem strandRSlideRFlat_hom_eq (X T P Q : B) :
    𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (P ⊗ Q) T X).inv ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ◁ ((assocCounit X (P ⊗ Q) T).hom) ⊗≫
      (assocUnit (Q ⊗ P) T X).hom ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ⊗≫
      (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ◁ ((assocCounit X (P ⊗ Q) T).inv) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (braid Q P ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X))) ◁ ((hexS (P ⊗ Q) T X).hom ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).hom ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).inv ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).hom ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).hom ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).inv ▷ (((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((hexS (Q ⊗ P) T X).inv ▷ (((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ braid ((Q ⊗ P) ⊗ T) X) ◁ ((assocInvNat (𝟙 X) (braid Q P) (𝟙 T)).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ braid ((Q ⊗ P) ⊗ T) X ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ◁ ((assocCounit X (P ⊗ Q) T).hom) ⊗≫
      (assocUnit (Q ⊗ P) T X).inv ▷ (braid ((Q ⊗ P) ⊗ T) X ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ⊗≫
      (braid ((Q ⊗ P) ⊗ T) X) ◁ ((assocCounit X (Q ⊗ P) T).inv ▷ ((𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assocUnit (Q ⊗ P) T X).hom ▷ (braid ((Q ⊗ P) ⊗ T) X ≫ assocInv X (Q ⊗ P) T ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((hexS (Q ⊗ P) T X).hom ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).hom ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).inv ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) =
      𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((braidInterchange Q T P X).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) :=
  (strandRSlideRFlat_moves₁ X T P Q).trans ((strandRSlideRFlat_moves₂ X T P Q).trans ((strandRSlideRFlat_moves₃ X T P Q).trans ((strandRSlideRFlat_moves₄ X T P Q).trans ((strandRSlideRFlat_moves₅ X T P Q).trans ((strandRSlideRFlat_moves₆ X T P Q).trans ((strandRSlideRFlat_moves₇ X T P Q).trans ((strandRSlideRFlat_moves₈ X T P Q))))))))

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `strandSlideLFlat_eq` (BrickStrandSlideLF), at the same arguments. -/
theorem strandRSlideRFlat_eq (X T P Q : B) :
    strandRSlideRFlat X T P Q = strandRSlideWhiskerRight X T P Q := by
  unfold strandRSlideRFlat strandRSlideWhiskerRight
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorRightIso₆₆_symm, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (P ⊗ Q) T X).inv ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ◁ ((assocCounit X (P ⊗ Q) T).hom) ⊗≫
        (assocUnit (Q ⊗ P) T X).hom ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ⊗≫
        (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ◁ ((assocCounit X (P ⊗ Q) T).inv) ⊗≫
        (assoc (Q ⊗ P) T X) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (braid Q P ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X))) ◁ ((hexS (P ⊗ Q) T X).hom ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).hom ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).inv ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).hom ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).hom ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).inv ▷ (((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X) ◁ ((hexS (Q ⊗ P) T X).inv ▷ (((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ braid ((Q ⊗ P) ⊗ T) X) ◁ ((assocInvNat (𝟙 X) (braid Q P) (𝟙 T)).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ braid ((Q ⊗ P) ⊗ T) X ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ◁ ((assocCounit X (P ⊗ Q) T).hom) ⊗≫
        (assocUnit (Q ⊗ P) T X).inv ▷ (braid ((Q ⊗ P) ⊗ T) X ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ⊗≫
        (braid ((Q ⊗ P) ⊗ T) X) ◁ ((assocCounit X (Q ⊗ P) T).inv ▷ ((𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        (assocUnit (Q ⊗ P) T X).hom ▷ (braid ((Q ⊗ P) ⊗ T) X ≫ assocInv X (Q ⊗ P) T ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) ⊗≫
        (assoc (Q ⊗ P) T X) ◁ ((hexS (Q ⊗ P) T X).hom ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).hom ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).inv ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((braidInterchange Q T P X).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := strandRSlideRFlat_hom_eq X T P Q
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

