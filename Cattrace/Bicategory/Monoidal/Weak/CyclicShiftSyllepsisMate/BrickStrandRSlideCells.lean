import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransportR

/-!
# The slide cells of a RIGHT strand whose block crossing is open, and the two openings

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideCells` (md5 8bc2afe1): definitions only. A right strand `X` crosses three objects; its block crossing is open — written as the three single crossings with their
associators (the hexagon `S` twice) — in one of two bracketings, the letterwise images of LA's `L(X; P, Q, T)` and `R(X; P, Q, T)`. The two
openings `strandRBlockOpenR X P Q T : b_{T⊗(Q⊗P),X} ≅ …` (`hexSVar₁`, then `hexSVar₁TensorLeft`) and `strandRBlockOpenL X P Q T : b_{(T⊗Q)⊗P,X} ≅ …`
(`hexSVar₁`, then `hexSVar₁TensorRight`), and the four slide cells — `X`, its block open, passes ONE letter of a word under `− ⊗ X`:
`strandRSlideWhiskerLeft X P Q T` (letter `T ⊗ b_{Q,P}`), `strandRSlideWhiskerRight X T P Q` (letter `b_{Q,P} ⊗ T`), `strandRSlideAssoc X P Q T`
(letter `a_{T,Q,P}`), `strandRSlideAssocInv X P Q T` (letter `a•_{T,Q,P}`). The identities are in `BrickStrandRSlideL/R/A/Ai`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
section Cells

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The letterwise mirror of `strandSlideWhiskerRight` (BrickStrandSlideCells), at the same arguments. -/
def strandRSlideWhiskerLeft (X P Q T : B) :
    ((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid Q P)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (𝟙 T) (braid Q P) (𝟙 X)) ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso (tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm) (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) (whiskerRightIso (assocInvNat (𝟙 T) (𝟙 X) (braid Q P)) ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso (tensorIdLeft T X (braid Q P)) ((braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((braidInterchange T Q X P).symm) (assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (whiskerRightIso ((tensorIdLeft X T (braid Q P)).symm) (assoc X T (P ⊗ Q))) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (assocNat (𝟙 X) (𝟙 T) (braid Q P)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideWhiskerLeft` (BrickStrandSlideCells), at the same arguments. -/
def strandRSlideWhiskerRight (X T P Q : B) :
    ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T ≅
      assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocNat (braid Q P) (𝟙 T) (𝟙 X)) ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X) (whiskerRightIso (tensorIdRight (braid Q P) T X) ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X) (whiskerRightIso ((braidInterchange Q T P X)) (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) (whiskerRightIso ((tensorIdRight (braid Q P) X T).symm) (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) (whiskerRightIso (assocInvNat (braid Q P) (𝟙 X) (𝟙 T)) ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X).symm T) (assoc X (P ⊗ Q) T)) ≪⊗≫
    whiskerLeftIso (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) (assocNat (𝟙 X) (braid Q P) (𝟙 T)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideAssocInv` (BrickStrandSlideCells), at the same arguments. -/
def strandRSlideAssoc (X P Q T : B) :
    (assoc T Q P ⊗ₘ 𝟙 X) ≫ assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≅
      assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≫ (𝟙 X ⊗ₘ assoc T Q P) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (pentagonator T Q P X) ((𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X) (whiskerRightIso ((assocNat (𝟙 T) (𝟙 Q) (braid P X)).symm) ((𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X) (whiskerRightIso (tensorIdLeft T Q (braid P X)) (assoc T Q (X ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assoc T Q (X ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) (whiskerRightIso ((assocCounit T (Q ⊗ X) P).symm) ((𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X)) (whiskerRightIso ((pentVar₂Mirror T Q X P).symm) (assoc T (Q ⊗ X) P ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocNat (𝟙 T) (braid Q X) (𝟙 P)).symm) ((𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ assoc T (X ⊗ Q) P) (whiskerRightIso (pentVar₁Mirror T X Q P) ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocUnit T (X ⊗ Q) P).symm) ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ assoc (T ⊗ X) Q P ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ assoc (T ⊗ X) Q P) (whiskerRightIso ((tensorIdRight (braid T X) Q P).symm) (assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocNat (braid T X) (𝟙 Q) (𝟙 P)).symm) (assoc X T (Q ⊗ P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ((pentagonator X T Q P).symm) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandSlideAssoc` (BrickStrandSlideCells), at the same arguments. -/
def strandRSlideAssocInv (X P Q T : B) :
    (assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P ≅
      assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((assocInv T Q P ⊗ₘ 𝟙 X) ≫ assoc (T ⊗ Q) P X) (whiskerRightIso ((assocUnit T Q (P ⊗ X))) ((𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso ((assocInv T Q P ⊗ₘ 𝟙 X)) (whiskerRightIso ((pentagonator T Q P X).symm) (assocInv T Q (P ⊗ X) ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit ((assocCounit T Q P).symm) X).symm) (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X) ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ assocInv T Q (P ⊗ X)) (whiskerRightIso ((tensorIdLeft T Q (braid P X)).symm) (assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X)) (whiskerRightIso ((assocInvNat (𝟙 T) (𝟙 Q) (braid P X)).symm) (assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ assocInv T Q (X ⊗ P)) (whiskerRightIso (pentVar₂Mirror T Q X P) (((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X))) (whiskerRightIso ((assocCounit T Q (X ⊗ P))) ((𝟙 T ⊗ₘ assocInv Q X P) ≫ assocInv T (Q ⊗ X) P ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P)) (whiskerRightIso ((assocInvNat (𝟙 T) (braid Q X) (𝟙 P)).symm) ((assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ assocInv T (X ⊗ Q) P ≫ (assocInv T X Q ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocUnit (T ⊗ X) Q P)) (((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P))) (whiskerRightIso ((pentVar₁Mirror T X Q P).symm) (assocInv (T ⊗ X) Q P ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso ((assocInvNat (braid T X) (𝟙 Q) (𝟙 P)).symm) ((assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) (whiskerRightIso (tensorIdRight (braid T X) Q P) (assocInv (X ⊗ T) Q P ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P))) (whiskerRightIso (pentVar₂Mirror X T Q P) (assoc X (T ⊗ Q) P)) ≪⊗≫
    whiskerLeftIso (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) ≫ (𝟙 X ⊗ₘ assocInv T Q P)) ((assocCounit X (T ⊗ Q) P)) ≪⊗≫
    Iso.refl _

end Cells

section Openings

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandBlockOpenL` (BrickStrandSlideCells), at the same arguments. -/
def strandRBlockOpenR (X P Q T : B) :
    braid (T ⊗ (Q ⊗ P)) X ≅ assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P) :=
  hexSVar₁ T (Q ⊗ P) X ≪⊗≫ whiskerLeftIso (assoc T (Q ⊗ P) X) (whiskerRightIso (hexSVar₁TensorLeft X P Q T) (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandBlockOpenR` (BrickStrandSlideCells), at the same arguments. -/
def strandRBlockOpenL (X P Q T : B) :
    braid ((T ⊗ Q) ⊗ P) X ≅ assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P) ≫ assoc X (T ⊗ Q) P :=
  hexSVar₁ (T ⊗ Q) P X ≪⊗≫ whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) (whiskerRightIso (hexSVar₁TensorRight P X Q T) (assoc X (T ⊗ Q) P)) ≪⊗≫
    Iso.refl _

end Openings

end BraidedMonoidalBicategory
end Cattrace

