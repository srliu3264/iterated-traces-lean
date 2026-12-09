import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1a

/-!
# Region 6f₅c₁b0 of the MIRROR mate identity: the second half of Step 6 of `cyclicShiftMirrorBHead₁` as cores in context

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1b0` (md5 05c2d40d; DESIGN57.md §7.6.P0 M-(B), block B1). The step is its core whiskered by its untouched context (`bhStepMirror…_eq_core`; definitions and coherence proofs).
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBHStep₆Suffix` (lower module Region6f5c1b0). -/
def cyclicShiftMirrorBHStep₆Suffix (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso ((assocUnit S' R (S ⊗ R')).symm) (cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (tensorIdRight (braid S' R) S R').symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid S' R) (𝟙 S) (𝟙 R')).symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S' S R').symm (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S' S R').symm)) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')).symm ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBHW₆ R R' S S')

/-- The letterwise mirror of `cyclicShiftBCSixSuffix` (lower module Region6f5c1b0). -/
def cyclicShiftMirrorBCSixSuffix (R R' S S' : B) :=
  whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso ((assocUnit S' R (S ⊗ R')).symm) (cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (tensorIdRight (braid S' R) S R').symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid S' R) (𝟙 S) (𝟙 R')).symm (assoc R S' (S ⊗ R') ≫ cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S' S R').symm (cyclicShiftMirrorBHRest R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S' S R').symm)) ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')).symm ((𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBCTail₆f R R' S S')

/-- The letterwise mirror of `bhStep₆Suffix_eq_core` (lower module Region6f5c1b0). -/
theorem bhStepMirror₆Suffix_eq_core (R R' S S' : B) :
    cyclicShiftMirrorBHStep₆Suffix R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S') (cyclicShiftMirrorBCSixSuffix R R' S S') ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftMirrorBHStep₆Suffix, cyclicShiftMirrorBCSixSuffix, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

