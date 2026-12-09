import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f4fR

/-!
# Region 6f₄f-R3 of the MIRROR mate identity: `s3ᵐ` of `Reduceᵐ₅` as its frame block followed by the Yang–Baxter cell

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fR3` (md5 421e95fa): `cyclicShiftMirrorReduce₅Step3` is `cyclicShiftMirrorRed₅EBlock`
followed by `breenFramedIsoMirrorR S R' R` under `− ⊗ S'`.
One coherence statement (`ext`, the definitions unfolded, `bicategory`), as in the lower module.
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `pentagonator ↔ pentRev`, `whiskerLeftEquiv* X ε ↦ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `tensorLeftIso₆₆ X e ↦ tensorRightIso₆₆ eᵐ X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `reduce₅Step3_eq_blocks` (lower module Region6f4fR3). -/
theorem reduceMirror₅Step3_eq_blocks (R R' S S' : B) :
    cyclicShiftMirrorReduce₅Step3 R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S')) (whiskerRightIso (cyclicShiftMirrorRed₅EBlock R R' S S') (assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S R' R) S') (assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorReduce₅Step3, cyclicShiftMirrorRed₅EBlock, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

