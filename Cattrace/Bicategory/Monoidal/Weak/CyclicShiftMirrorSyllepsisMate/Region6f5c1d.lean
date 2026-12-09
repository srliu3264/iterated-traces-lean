import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1a

/-!
# Region 6f₅c₁d of the MIRROR mate identity: Step 8 of `cyclicShiftMirrorBHead₁` as cores in context

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1d` (md5 d7266e9c; DESIGN57.md §7.6.P0 M-(B), block B1). The step is its core whiskered by its untouched context (`bhStepMirror…_eq_core`; definitions and coherence proofs).
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bhStep₈Suffix` (lower module Region6f5c1d). -/
private def bhStepMirror₈Suffix (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 S') (braid R' S) (𝟙 R)).symm (cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R) (assoc S' (S ⊗ R') R ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBHW₈ R R' S S')

/-- The letterwise mirror of `bcEightSuffix` (lower module Region6f5c1d). -/
private def bcEightSuffixMirror (R R' S S' : B) :=
  whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (tensorIdRight (braid R' S') S R).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (braid R' S') (𝟙 S) (𝟙 R)).symm (assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit (S' ⊗ R') S R).symm) ((assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R)) (assocNat (𝟙 S') (braid R' S) (𝟙 R)).symm ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S S') R) (assoc S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBCLeft₈ R R' S S')

/-- The letterwise mirror of `bhStep₈_eq_suffix` (lower module Region6f5c1d). -/
private theorem bhStepMirror₈_eq_suffix (R R' S S' : B) :
    cyclicShiftMirrorBHStep₈ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 R') (braid S S') (𝟙 R)).symm ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' S) R).symm (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator R' S' S R) (assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((assocUnit R' S' (S ⊗ R)).symm) ((braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ cyclicShiftMirrorBHN R R' S S')) ≪⊗≫
      bhStepMirror₈Suffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bcEightSuffix_eq` (lower module Region6f5c1d). -/
private theorem bcEightSuffixMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorBCEight R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 R') (braid S S') (𝟙 R)).symm ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' S) R).symm (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator R' S' S R) (assocInv R' S' (S ⊗ R) ≫ (braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((assocUnit R' S' (S ⊗ R)).symm) ((braid R' S' ⊗ₘ 𝟙 (S ⊗ R)) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)))) ≪⊗≫
      bcEightSuffixMirror R R' S S' :=
  rfl

/-- The letterwise mirror of `bhStep₈Suffix_eq_core` (lower module Region6f5c1d). -/
private theorem bhStepMirror₈Suffix_eq_core (R R' S S' : B) :
    bhStepMirror₈Suffix R R' S S' = Iso.refl _ ≪⊗≫
      whiskerRightIso (bcEightSuffixMirror R R' S S') (cyclicShiftMirrorBHN R R' S S') ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bhStepMirror₈Suffix, bcEightSuffixMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bhStep₈_eq_core` (lower module Region6f5c1d). -/
theorem bhStepMirror₈_eq_core (R R' S S' : B) :
    cyclicShiftMirrorBHStep₈ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorBCEight R R' S S') (cyclicShiftMirrorBHN R R' S S') ≪⊗≫
      Iso.refl _ := by
  rw [bhStepMirror₈_eq_suffix, bcEightSuffixMirror_eq, bhStepMirror₈Suffix_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

