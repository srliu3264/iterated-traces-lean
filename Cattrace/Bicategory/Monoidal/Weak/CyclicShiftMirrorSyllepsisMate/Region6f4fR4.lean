import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4fR

/-!
# Region 6f₄f-R4 of the MIRROR mate identity: `s4ᵐ` of `Reduceᵐ₅` and frame A with the far move as the front block

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fR4` (md5 040c069b): `cyclicShiftMirrorReduce₅Step4` and
`cyclicShiftMirrorRedFrame₅A ≪≫ cyclicShiftMirrorRedFar₅` are both `cyclicShiftMirrorRed₅FrontBlock` whiskered.
One coherence statement (`ext`, the definitions unfolded, `bicategory`), as in the lower module.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `pentagonator ↔ pentRev`, `whiskerLeftEquiv* X ε ↦ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `tensorLeftIso₆₆ X e ↦ tensorRightIso₆₆ eᵐ X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `reduce₅Step4_eq_block` (lower module Region6f4fR4). -/
theorem reduceMirror₅Step4_eq_block (R R' S S' : B) :
    cyclicShiftMirrorReduce₅Step4 R R' S S' = Iso.refl _ ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorRed₅FrontBlock R R' S S') ((𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorReduce₅Step4, cyclicShiftMirrorRed₅FrontBlock, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  bicategory

/-- The letterwise mirror of `redFrame₅A_far_eq_block` (lower module Region6f4fR4). -/
theorem redFrameMirror₅A_far_eq_block (R R' S S' : B) :
    cyclicShiftMirrorRedFrame₅A R R' S S' ≪≫ cyclicShiftMirrorRedFar₅ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorRed₅FrontBlock R R' S S') ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorRedFrame₅A, cyclicShiftMirrorRedFar₅, cyclicShiftMirrorRed₅FrontBlock, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

