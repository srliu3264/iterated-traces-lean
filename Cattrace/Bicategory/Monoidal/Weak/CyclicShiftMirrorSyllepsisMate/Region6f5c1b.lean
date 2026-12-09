import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1b0

/-!
# Region 6f₅c₁b of the MIRROR mate identity: Step 6 of `cyclicShiftMirrorBHead₁` as cores in context

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1b` (md5 009229d0; DESIGN57.md §7.6.P0 M-(B), block B1). The step is its core whiskered by its untouched context (`bhStepMirror…_eq_core`; definitions and coherence proofs).
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bhStep₆_eq_suffix` (lower module Region6f5c1b). -/
private theorem bhStepMirror₆_eq_suffix (R R' S S' : B) :
    cyclicShiftMirrorBHStep₆ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit S' (R ⊗ S) R').symm) ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ (𝟙 S' ⊗ₘ assocInv S R R')) (whiskerRightIso (assocInvNat (𝟙 S') (braid S R) (𝟙 R')) (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S') (whiskerRightIso ((assocCounit S' S (R ⊗ R')).symm) ((𝟙 S' ⊗ₘ assocInv S R R') ≫ assocInv S' (S ⊗ R) R' ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S' ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (pentVar₂Mirror S' S R R').symm (((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R').symm (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') (assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      cyclicShiftMirrorBHStep₆Suffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bcSixSuffix_eq` (lower module Region6f5c1b). -/
private theorem bcSixSuffixMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorBCSix R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ (braid S R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit S' (R ⊗ S) R').symm) ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R R')) (whiskerRightIso (assocInvNat (𝟙 S') (braid S R) (𝟙 R')) (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerRightIso ((assocCounit S' S (R ⊗ R')).symm) ((𝟙 S' ⊗ₘ assocInv S R R') ≫ assocInv S' (S ⊗ R) R' ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S') ≪⊗≫
      whiskerLeftIso (assocInv S' S (R ⊗ R')) (whiskerRightIso (pentVar₂Mirror S' S R R').symm (((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R').symm (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      whiskerLeftIso (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid S R) ⊗ₘ 𝟙 R') ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') (assocInv S' R (S ⊗ R') ≫ cyclicShiftMirrorBHQ' R R' S S')) ≪⊗≫
      cyclicShiftMirrorBCSixSuffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bhStep₆_eq_core` (lower module Region6f5c1b). -/
theorem bhStepMirror₆_eq_core (R R' S S' : B) :
    cyclicShiftMirrorBHStep₆ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₀ R R' S S') (cyclicShiftMirrorBCSix R R' S S') ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₂ R R' S S') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      Iso.refl _ := by
  rw [bhStepMirror₆_eq_suffix, bcSixSuffixMirror_eq, bhStepMirror₆Suffix_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

