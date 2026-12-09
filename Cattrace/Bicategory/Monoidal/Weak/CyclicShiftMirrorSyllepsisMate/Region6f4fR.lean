import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4fD

/-!
# Region 6f₄f-R of the MIRROR mate identity: the three frame blocks of `Reduceᵐ₅`'s steps `s3ᵐ–s5ᵐ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fR` (md5 0d4967c3). The frame cells of `s4ᵐ`, `s3ᵐ`, `s5ᵐ` of `cyclicShiftMirrorReduce₅`
restricted to the letters they touch: `cyclicShiftMirrorRed₅FrontBlock` (the `s4ᵐ` block with its far move), `cyclicShiftMirrorRed₅EBlock` (the frame part
of `s3ᵐ`), `cyclicShiftMirrorRed₅PentBlock` (the frame part of `s5ᵐ`). Definitions only.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `pentagonator ↔ pentRev`, `whiskerLeftEquiv* X ε ↦ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `tensorLeftIso₆₆ X e ↦ tensorRightIso₆₆ eᵐ X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftRed₅FrontBlock` (lower module Region6f4fR). -/
def cyclicShiftMirrorRed₅FrontBlock (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat (braid R' S) (𝟙 S') (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' S) S' R) (assocInv (S ⊗ R') S' R)) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R))) (whiskerRightIso (cyclicShiftMirrorFrameF R R' S S') ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)))) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R))) ((assocNat (𝟙 S) (𝟙 R') (braid S' R)).symm ≪≫ whiskerRightIso (tensorIdLeft S R' (braid S' R)) (assoc S R' (R ⊗ S'))) ≪⊗≫
    whiskerRightIso (braidInterchange R' S' S R) (assoc S R' (R ⊗ S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRed₅EBlock` (lower module Region6f4fR). -/
def cyclicShiftMirrorRed₅EBlock (R R' S S' : B) :
    (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≅
      assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorFrameE R R' S S') (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 S) (braid R' R) (𝟙 S')) ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S').symm (((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRed₅PentBlock` (lower module Region6f4fR). -/
def cyclicShiftMirrorRed₅PentBlock (R R' S S' : B) :
    (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≅
      assocInv (R' ⊗ S) R S' ≫ ((braid R' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S')) (pentRev S R' R S') ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (R ⊗ S'))) (whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) (assocInv (S ⊗ R') R S')) ≪⊗≫
    (whiskerRightIso (tensorIdRight (braid R' S) R S').symm (assocInv (S ⊗ R') R S') ≪≫ assocInvNat (braid R' S) (𝟙 R) (𝟙 S')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace

