import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRSlideKillCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f

/-!
# The N-window of a type-L slide of a right strand — moves (part 1 of 4)

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of RB's `BrickStrandSlideKillWindowM1` (md5 f4377067): hom-level move chain of `strandRSlideNWin_right_eq_left` (windows `strandRSlideNWin_window…`; BRK-N in its other orientation, LA's
BrickKillInterchange, generic; the nested-counit lemmas exchange: SL-L ↔ SL-R, SL-Raᵐ ↔ SL-La).
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `strandSlideNWin_window₁` (BrickStrandSlideKillWindowM1), at the same arguments. -/
theorem strandRSlideNWin_window₁ (X P Q T : B) :
    𝟙 ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q)) ⊗≫
      ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P))) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv) ⊗≫
      (whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ (assocInv T X (Q ⊗ P)) ⊗≫
      𝟙 (assocInv T X (Q ⊗ P)) = 𝟙 ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q)) ⊗≫
      (assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ (((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q)) ⊗≫
      (assocInv T X (Q ⊗ P)) ◁ ((tensorIdLeft T X (braid Q P)).hom ▷ (((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q))) ⊗≫
      (assocInv T X (Q ⊗ P) ≫ (𝟙 (T ⊗ X) ⊗ₘ braid Q P)) ◁ ((tensorIdLeft T X (braid P Q)).hom) ⊗≫
      (assocInv T X (Q ⊗ P)) ◁ ((whiskerLeftEquivCounit (T ⊗ X) (syllepsis Q P)).hom) ⊗≫
      𝟙 (assocInv T X (Q ⊗ P)) := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerLeftEquivCounit_nested_eq T X (syllepsis Q P))
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  have h' : (whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ assocInv T X (Q ⊗ P) ≫ (λ_ (assocInv T X (Q ⊗ P))).hom = 𝟙 _ ⊗≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ◁ (assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).hom ⊗≫ (assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q) ⊗≫ assocInv T X (Q ⊗ P) ◁ ((tensorIdLeft T X (braid Q P)).hom ▷ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q) ≫ (𝟙 (T ⊗ X) ⊗ₘ braid Q P) ◁ (tensorIdLeft T X (braid P Q)).hom) ⊗≫ assocInv T X (Q ⊗ P) ◁ (whiskerLeftEquivCounit (T ⊗ X) (syllepsis Q P)).hom ⊗≫ 𝟙 _ := h
  calc _ = 𝟙 _ ⊗≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ◁ (assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv ⊗≫
        ((whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ assocInv T X (Q ⊗ P) ≫ (λ_ (assocInv T X (Q ⊗ P))).hom) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv ≫ (assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).hom) ⊗≫
          (assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q) ⊗≫
          assocInv T X (Q ⊗ P) ◁ ((tensorIdLeft T X (braid Q P)).hom ▷ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q) ≫ (𝟙 (T ⊗ X) ⊗ₘ braid Q P) ◁ (tensorIdLeft T X (braid P Q)).hom) ⊗≫
          assocInv T X (Q ⊗ P) ◁ (whiskerLeftEquivCounit (T ⊗ X) (syllepsis Q P)).hom ⊗≫
          𝟙 _ := by
          rw [h']
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory

/-- The letterwise mirror of `strandSlideNWin_moves₁` (BrickStrandSlideKillWindowM1), at the same arguments. -/
theorem strandRSlideNWin_moves₁ (X P Q T : B) :
    𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ◁ ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q)) ◁ ((braidInterchange T P X Q).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q)) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) =
      𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
      (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
      (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ◁ ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q)) ◁ ((braidInterchange T P X Q).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q)) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid Q P)).hom ▷ (((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((tensorIdLeft T X (braid Q P)).hom ▷ (((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (𝟙 (T ⊗ X) ⊗ₘ braid Q P)) ◁ ((tensorIdLeft T X (braid P Q)).hom ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P)) ◁ ((whiskerLeftEquivCounit (T ⊗ X) (syllepsis Q P)).hom ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
      𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) := by
  calc _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
        (_ ◁ (𝟙 (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ◁ ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv) ⊗≫ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫ (assocInv T X (P ⊗ Q)) ◁ ((braidInterchange T P X Q).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫ (assocInv T X (P ⊗ Q)) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫ (assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ⊗≫ 𝟙 ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≫ (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q)) ▷ _) ⊗≫
        (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
        (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
        𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) := by bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
          (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((_ ◁ (𝟙 (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ◁ ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv) ⊗≫ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫ (assocInv T X (P ⊗ Q)) ◁ ((braidInterchange T P X Q).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫ (assocInv T X (P ⊗ Q)) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫ (assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) ⊗≫ 𝟙 ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid P Q)) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ≫ (tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ _)) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ (assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 (((𝟙 T ⊗ₘ braid Q P) ⊗ₘ 𝟙 X) ≫ assoc T (P ⊗ Q) X ≫ (𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
          (assocNat (𝟙 T) (braid Q P) (𝟙 X)).hom ▷ ((𝟙 T ⊗ₘ assoc P Q X) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid Q X)) ≫ (𝟙 T ⊗ₘ assocInv P X Q) ≫ (𝟙 T ⊗ₘ (braid P X ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc X P Q) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q))) ⊗≫
          (assoc T (Q ⊗ P) X) ◁ ((tensorLeftIso₆₆ T (breenFramedIsoMirrorR Q P X).symm).hom ▷ (assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q) ≫ (𝟙 X ⊗ₘ assocInv T P Q) ≫ (𝟙 X ⊗ₘ assoc T P Q) ≫ (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc X T (P ⊗ Q)) ◁ ((whiskerLeftEquivUnit X ((assocCounit T P Q).symm)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((assocNat (𝟙 X) (𝟙 T) (braid P Q)).inv) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ (braid T X ⊗ₘ 𝟙 (P ⊗ Q))) ◁ ((tensorIdLeft X T (braid P Q)).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q)) ◁ ((braidInterchange T P X Q).hom ▷ (assoc X T (Q ⊗ P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ (𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q)) ◁ ((tensorIdLeft T X (braid P Q)).inv ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
          (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P)) ◁ ((𝟙 ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P)) ≫ assocInv T X (P ⊗ Q) ≫ ((𝟙 T ⊗ₘ 𝟙 X) ⊗ₘ braid P Q)) ⊗≫ ((𝟙 T ⊗ₘ (𝟙 X ⊗ₘ braid Q P))) ◁ ((assocInvNat (𝟙 T) (𝟙 X) (braid P Q)).inv) ⊗≫ (whiskerLeftEquivCounit T (whiskerLeftEquivCounit X (syllepsis Q P))).hom ▷ (assocInv T X (Q ⊗ P)) ⊗≫ 𝟙 (assocInv T X (Q ⊗ P))) ▷ ((braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P))) ⊗≫
          𝟙 (assoc T (Q ⊗ P) X ≫ (𝟙 T ⊗ₘ assoc Q P X) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid P X)) ≫ (𝟙 T ⊗ₘ assocInv Q X P) ≫ (𝟙 T ⊗ₘ (braid Q X ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc X Q P) ≫ assocInv T X (Q ⊗ P) ≫ (braid T X ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc X T (Q ⊗ P)) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [strandRSlideNWin_window₁ X P Q T]
      bicategory

end BraidedMonoidalBicategory
end Cattrace

