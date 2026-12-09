import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandRBlockCloseM2

/-!
# The closing of an L-open block of a right strand: the path form is the strand form

Brick for Stage 3 of the mirror node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02; CS's fit of 2026-12-02 for the
right-strand twins: at the lower argument lists, beside the lower brick). The right-strand twin of RB2's `BrickStrandBlockClose` (md5 68fa28b3): A right strand `X` crosses three letters one by one, in the bracketing of `strandRBlockOpenL` without its last two letters. The path form
closes the three crossings into the block crossing by the path's own cells (the hexagon `S` twice — `(tensorRightIso₃₃ (hexS T Q X) P)⁻¹`,
`(hexS (T ⊗ Q) P X)⁻¹` — with the units and counits of the associator pairs); the strand form inserts the two missing letters with their
partners and closes by `(strandRBlockOpenL X P Q T)⁻¹`. `strandRBlockCloseL X P Q T` is the strand form (three cells), `strandRBlockCloseLPath X P Q T` the path form (six cells);
`strandRBlockCloseL_hom_eq_Path` is the equation of 2-cells on the bare window (6 moves, BrickStrandRBlockCloseM1–M2),
`strandRBlockCloseL_eq_Path` the equation of isomorphisms. Used by the mirror P′-side (mirror Region6f5a) at the mirrored letters.
Every declaration is the letterwise mirror (hand BB's generic mirror `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `hexR ↔ hexS` with their variations, `pentagonator ↔ pentRev`, `pentVar₁/₂ X Y Z W ↦ pentVar₁/₂Mirror W Z Y X`, `tensorIdLeft ↔ tensorIdRight`, `tensorLeftIso… X e ↔ tensorRightIso… eᵐ X`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `braidNat f g ↦ braidNat gᵐ fᵐ`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`)
of the lower declaration of the same place, statement and proof, at the same argument list (`strandSlide… ↦ strandRSlide…` with the letter types exchanged: `WhiskerRight ↔ WhiskerLeft`, `AssocInv ↔ Assoc`, `strandBlockOpenL/R ↦ strandRBlockOpenR/L`; `strandBlockCloseR… ↦ strandRBlockCloseL…`; the zigzag window is `whiskerRight_assocInv_unitHom_counitHom_window` (BrickStrandRSlideAiK)).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The letterwise mirror of `strandBlockCloseR` (BrickStrandBlockClose), at the same arguments. -/
def strandRBlockCloseL (X P Q T : B) :
    assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≅
      braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).symm) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocUnit X (T ⊗ Q) P)) ((assocInv X T Q ⊗ₘ 𝟙 P))) ≪⊗≫
    whiskerRightIso ((strandRBlockOpenL X P Q T).symm) (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandBlockCloseRPath` (BrickStrandBlockClose), at the same arguments. -/
def strandRBlockCloseLPath (X P Q T : B) :
    assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≅
      braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ((tensorRightIso₃₃ (hexS T Q X) P).symm) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) (whiskerRightIso (whiskerRightEquivCounit ((assocUnit T Q X).symm) P) ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) (whiskerRightIso ((assocUnit X (T ⊗ Q) P)) ((assocInv X T Q ⊗ₘ 𝟙 P))) ≪⊗≫
    whiskerLeftIso (assoc (T ⊗ Q) P X) (whiskerRightIso ((hexS (T ⊗ Q) P X).symm) (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ≪⊗≫
    whiskerRightIso ((assocUnit (T ⊗ Q) P X).symm) (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ≪⊗≫
    whiskerLeftIso (braid ((T ⊗ Q) ⊗ P) X) (whiskerRightIso ((assocCounit X (T ⊗ Q) P)) (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `strandBlockCloseR_hom_eq_Path` (BrickStrandBlockClose), at the same arguments. -/
theorem strandRBlockCloseL_hom_eq_Path (X P Q T : B) :
    𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (strandRBlockOpenL X P Q T).inv ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
      𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) =
      𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
      (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
      𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) :=
  (strandRBlockCloseL_moves₁ X P Q T).trans ((strandRBlockCloseL_moves₂ X P Q T))

set_option maxHeartbeats 1000000 in
/-- The letterwise mirror of `strandBlockCloseR_eq_Path` (BrickStrandBlockClose), at the same arguments. -/
theorem strandRBlockCloseL_eq_Path (X P Q T : B) :
    strandRBlockCloseL X P Q T = strandRBlockCloseLPath X P Q T := by
  unfold strandRBlockCloseL strandRBlockCloseLPath
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
        (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ◁ ((whiskerRightEquivCounit ((assocUnit X T Q).symm) P).inv) ⊗≫
        (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P) ≫ (assoc X T Q ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
        (strandRBlockOpenL X P Q T).inv ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
        𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) := by bicategory
    _ = 𝟙 (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P) ≫ ((𝟙 T ⊗ₘ braid Q X) ⊗ₘ 𝟙 P) ≫ (assocInv T X Q ⊗ₘ 𝟙 P) ≫ ((braid T X ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 P)) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (assoc T Q X ⊗ₘ 𝟙 P)) ◁ ((tensorRightIso₃₃ (hexS T Q X) P).inv) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P) ◁ ((whiskerRightEquivCounit ((assocUnit T Q X).symm) P).hom ▷ ((braid (T ⊗ Q) X ⊗ₘ 𝟙 P) ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assoc (T ⊗ Q) P X ≫ (𝟙 (T ⊗ Q) ⊗ₘ braid P X) ≫ assocInv (T ⊗ Q) X P ≫ (braid (T ⊗ Q) X ⊗ₘ 𝟙 P)) ◁ ((assocUnit X (T ⊗ Q) P).hom ▷ ((assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assoc (T ⊗ Q) P X) ◁ ((hexS (T ⊗ Q) P X).inv ▷ (assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          (assocUnit (T ⊗ Q) P X).inv ▷ (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ assoc X (T ⊗ Q) P ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) ⊗≫
          (braid ((T ⊗ Q) ⊗ P) X) ◁ ((assocCounit X (T ⊗ Q) P).hom ▷ (assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P))) ⊗≫
          𝟙 (braid ((T ⊗ Q) ⊗ P) X ≫ assocInv X (T ⊗ Q) P ≫ (assocInv X T Q ⊗ₘ 𝟙 P)) := strandRBlockCloseL_hom_eq_Path X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace

