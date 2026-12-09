import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1a

/-!
# Region 6f₅c₁e of the MIRROR mate identity: Step 10 of `cyclicShiftMirrorBHead₁` as cores in context

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1e` (md5 54f3bd3a; DESIGN57.md §7.6.P0 M-(B), block B1). The step is its core whiskered by its untouched context (`bhStepMirror…_eq_core`; definitions and coherence proofs).
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bhStep₁₀Suffix` (lower module Region6f5c1e). -/
private def bhStepMirror₁₀Suffix (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S (S' ⊗ R') R) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S') (whiskerRightIso (assocNat (𝟙 S) (braid R' S') (𝟙 R)) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) (whiskerRightIso (pentVar₁Mirror S S' R' R).symm ((𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) (whiskerRightIso (tensorIdLeft S S' (braid R' R)).symm (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₃' R R' S S' ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 S') (braid R' R)).symm (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R') ((assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S) (braid S' R) (𝟙 R')) (assocInv S (R ⊗ S') R' ≫ (assocInv S R S' ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R'))) (whiskerRightIso (pentVar₁Mirror S R S' R').symm ((𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ assocInv S R (S' ⊗ R')) (whiskerRightIso (tensorIdLeft S R (braid S' R')).symm ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₉' R R' S S' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R')) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 R) (braid S' R')).symm ((braid S R ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ (braid S R ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S') (whiskerRightIso (tensorIdRight (braid S R) R' S').symm (assocInv (R ⊗ S) R' S' ≫ assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S') (whiskerRightIso (assocInvNat (braid S R) (𝟙 R') (𝟙 S')) (assoc (R ⊗ S) R' S' ≫ assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R S R' S').symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivCounit R ((assocUnit S R' S').symm)) (assocInv R (S ⊗ R') S' ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₅' R R' S S' ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R (S ⊗ R') S').symm) (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') (assocUnit R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≫ assoc R R' (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivUnit R ((assocCounit R' S S').symm)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₉' R R' S S') (whiskerRightIso ((pentVar₃ R R' S S').symm) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl (cyclicShiftMirrorOpenWord₅Fr R R' S S')

/-- The letterwise mirror of `bhStep₁₀_eq_suffix` (lower module Region6f5c1e). -/
private theorem bhStepMirror₁₀_eq_suffix (R R' S S' : B) :
    cyclicShiftMirrorBHStep₁₀ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (assocInvNat (braid S' S) (𝟙 R) (𝟙 R')).symm (cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R)) (whiskerRightIso (whiskerRightEquivCounit (syllepsis S S') (R ⊗ R')) (assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
      bhStepMirror₁₀Suffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bcTen_eq_suffix` (lower module Region6f5c1e). -/
private theorem bcTenMirror_eq_suffix (R R' S S' : B) :
    cyclicShiftMirrorBCTen R R' S S' = Iso.refl _ ≪⊗≫
      bhStepMirror₁₀Suffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bhStep₁₀_eq_core` (lower module Region6f5c1e). -/
theorem bhStepMirror₁₀_eq_core (R R' S S' : B) :
    cyclicShiftMirrorBHStep₁₀ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBCLeft₁₀ R R' S S') (whiskerRightIso (cyclicShiftMirrorBCKill R R' S S') (cyclicShiftMirrorBHM₂ R R' S S')) ≪⊗≫
      cyclicShiftMirrorBCTen R R' S S' ≪⊗≫ Iso.refl _ := by
  rw [bhStepMirror₁₀_eq_suffix, bcTenMirror_eq_suffix]
  ext
  simp only [cyclicShiftMirrorBCKill, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

