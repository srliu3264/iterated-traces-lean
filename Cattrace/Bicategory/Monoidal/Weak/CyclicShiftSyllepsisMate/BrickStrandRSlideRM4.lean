import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideRM3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideRM4

/-!
# The slide identity of type R of a right strand (a strand with open block passes `b_{Q,P} ⊗ T`) — moves (part 4 of 4)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideLM4` (md5 b64d6a34): hom-level move chain on the ten-letter window (one theorem per group of moves: pin by `bicategory`, `rw`, unpin), part of
`strandRSlideRFlat_eq`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
NOT twinned: the far-move window of the lower module, `strandSlideL_window₃` — its letterwise mirror is, up to the names of the letters, LA's landed
`strandSlideR_window₃` of the other crossing type (BrickStrandSlideRM4: the far move is its own mirror, the two types exchanged); the move chain cites that lemma
at the permuted letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideLFlat_moves₇` (BrickStrandSlideLM4), at the same arguments. -/
theorem strandRSlideRFlat_moves₇ (X T P Q : B) :
    𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).hom ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).inv ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).hom ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).inv ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) =
      𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
  calc _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).hom ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T)) ◁ (((whiskerRightEquivUnit ((assocCounit X Q P).symm) T).inv ≫ (whiskerRightEquivUnit ((assocCounit X Q P).symm) T).hom) ▷ (assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).inv ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ (((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).hom ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ▷ _ ≫ _ ◁ (assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).inv ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ (((whiskerRightEquivCounit ((assocUnit Q P X).symm) T).hom ≫ (whiskerRightEquivCounit ((assocUnit Q P X).symm) T).inv) ▷ ((braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory

/-- The letterwise mirror of `strandSlideLFlat_moves₈` (BrickStrandSlideLM4), at the same arguments. -/
theorem strandRSlideRFlat_moves₈ (X T P Q : B) :
    𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ ((𝟙 X ⊗ₘ braid Q P) ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ (braid (Q ⊗ P) X ⊗ₘ 𝟙 T) ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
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
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
  calc _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ (((tensorRightIso₃₃ (hexS Q P X) T).inv ▷ ((assoc X Q P ⊗ₘ 𝟙 T)) ▷ _ ≫ _ ◁ (assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom)) ⊗≫
        (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS Q P X) T).hom ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
        𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T)) ◁ (((tensorRightIso₃₃ (hexS Q P X) T).inv ≫ (tensorRightIso₃₃ (hexS Q P X) T).hom) ▷ ((assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T)))) ⊗≫
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [← whisker_exchange]
      bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((𝟙 ((braid Q P ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X)) ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X)) ⊗≫ (whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ⊗≫ 𝟙 ((𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)))) ▷ (assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirrorR Q P X) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T)) ◁ ((assocNat (𝟙 X) (braid Q P) (𝟙 T)).hom) ⊗≫
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [strandSlideR_window₃ T Q P X]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

