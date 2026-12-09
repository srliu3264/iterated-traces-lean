import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4b5k
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSlideRBoundaryLAK

/-!
# The slide identity of type R of a right strand (a strand with open block passes `b_{Q,P} ⊗ T`) — moves (part 1 of 4)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of LA's `BrickStrandSlideLM1` (md5 7cb87e15): hom-level move chain on the ten-letter window (one theorem per group of moves: pin by `bicategory`, `rw`, unpin), part of
`strandRSlideRFlat_eq`.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandSlideLFlat_moves₁` (BrickStrandSlideLM1), at the same arguments. -/
theorem strandRSlideRFlat_moves₁ (X T P Q : B) :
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
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ (assocInv (P ⊗ Q) T X ≫ braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T) ⊗≫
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
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
  calc _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (P ⊗ Q) T X).inv ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (_ ◁ (assocCounit X (P ⊗ Q) T).hom ≫ (assocUnit (Q ⊗ P) T X).hom ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ▷ _) ⊗≫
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
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (P ⊗ Q) T X).inv ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (assocUnit (Q ⊗ P) T X).hom ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ braid ((P ⊗ Q) ⊗ T) X) ◁ (((assocCounit X (P ⊗ Q) T).hom ≫ (assocCounit X (P ⊗ Q) T).inv)) ⊗≫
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
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ assocInv (P ⊗ Q) T X) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((assocUnit (P ⊗ Q) T X).inv) ⊗≫
          (assocUnit (Q ⊗ P) T X).hom ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
          (assoc (Q ⊗ P) T X) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
          𝟙 (assoc (Q ⊗ P) T X ≫ (braid Q P ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X)) ≫ assocInv (P ⊗ Q) T X)) ▷ (braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T) ⊗≫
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
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [Iso.hom_inv_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [Cattrace.MonoidalBicategory.assocNat_eq_unitInv_unit_assocInvNat (𝟙 X) (𝟙 T) (braid Q P)]
      bicategory

/-- The letterwise mirror of `strandSlideLFlat_moves₂` (BrickStrandSlideLM1), at the same arguments. -/
theorem strandRSlideRFlat_moves₂ (X T P Q : B) :
    𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X) ◁ ((hexS (P ⊗ Q) T X).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ (assocInv (P ⊗ Q) T X ≫ braid ((P ⊗ Q) ⊗ T) X ≫ assocInv X (P ⊗ Q) T ≫ assoc X (P ⊗ Q) T) ⊗≫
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
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
      (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
      (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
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
      𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
  calc _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
        (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
        (_ ◁ (hexS (P ⊗ Q) T X).inv ≫ (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ _) ▷ (assoc X (P ⊗ Q) T) ⊗≫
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
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ▷ (assoc X (P ⊗ Q) T)) ⊗≫
          (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (assoc (Q ⊗ P) T X ≫ (braid Q P ⊗ₘ (𝟙 T ⊗ₘ 𝟙 X))) ◁ (((hexS (P ⊗ Q) T X).inv ≫ (hexS (P ⊗ Q) T X).hom) ▷ (assoc X (P ⊗ Q) T)) ⊗≫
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
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid Q X) ⊗ₘ 𝟙 T) ≫ (assocInv P X Q ⊗ₘ 𝟙 T) ≫ ((braid P X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T ≫ (assoc P Q X ⊗ₘ 𝟙 T)) ◁ ((tensorRightIso₃₃ (hexS P Q X) T).inv ▷ ((assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit ((assocUnit P Q X).symm) T).hom ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T) ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ (assoc X P Q ⊗ₘ 𝟙 T) ≫ assoc X (P ⊗ Q) T)) ⊗≫
          (_ ◁ (whiskerRightEquivUnit ((assocCounit X P Q).symm) T).inv ≫ (𝟙 (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≫ assoc (P ⊗ Q) T X ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ⊗≫ (assocNat (braid Q P) (𝟙 T) (𝟙 X)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid T X) ≫ assocInv (P ⊗ Q) X T) ⊗≫ (assoc (Q ⊗ P) T X) ◁ ((whiskerNatLeft (braid Q P) (braidNat (𝟙 T) (𝟙 X))).hom ▷ (assocInv (P ⊗ Q) X T)) ⊗≫ (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X)) ◁ ((assocInvNat (braid Q P) (𝟙 X) (𝟙 T)).hom) ⊗≫ 𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T))) ▷ ((braid (P ⊗ Q) X ⊗ₘ 𝟙 T)) ▷ _) ▷ (assoc X (P ⊗ Q) T) ⊗≫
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
          𝟙 (assoc (Q ⊗ P) T X ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid T X) ≫ assocInv (Q ⊗ P) X T ≫ (assoc Q P X ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid P X) ⊗ₘ 𝟙 T) ≫ (assocInv Q X P ⊗ₘ 𝟙 T) ≫ ((braid Q X ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc X Q P ⊗ₘ 𝟙 T) ≫ assoc X (Q ⊗ P) T ≫ (𝟙 X ⊗ₘ (braid Q P ⊗ₘ 𝟙 T))) := by
      conv_lhs => rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

