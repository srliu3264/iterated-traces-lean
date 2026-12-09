import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1a

/-!
# Region 6f₅c₁c of the MIRROR mate identity: Steps 7 and 9 of `cyclicShiftMirrorBHead₁` as cores in context

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1c` (md5 065d59ec; DESIGN57.md §7.6.P0 M-(B), block B1). The step is its core whiskered by its untouched context (`bhStepMirror…_eq_core`; definitions and coherence proofs).
Letterwise mirror by `BB/cs/s3/gen_region.py` on `gm.py` (as Region6f5a0H1ᵐ: the words between SU2's letterwise `…OpenWord₀Fr/₅Fr`; left and right
contexts exchange).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bhStep₇Suffix` (lower module Region6f5c1c). -/
private def bhStepMirror₇Suffix (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid S' R')).symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R') (whiskerRightIso (braidInterchange S S' R R') (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBHW₇ R R' S S')

/-- The letterwise mirror of `bcSevenSuffix` (lower module Region6f5c1c). -/
private def bcSevenSuffixMirror (R R' S S' : B) :=
  whiskerLeftIso (assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid S' R')).symm (cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) S' R' ≫ (braid S R ⊗ₘ 𝟙 (S' ⊗ R'))) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) S' R') (whiskerRightIso (braidInterchange S S' R R') (assoc R S (R' ⊗ S') ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBCSeven₁ R R' S S')

/-- The letterwise mirror of `bhStep₇_eq_suffix` (lower module Region6f5c1c). -/
private theorem bhStepMirror₇_eq_suffix (R R' S S' : B) :
    cyclicShiftMirrorBHStep₇ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S S' R') ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S') (whiskerRightIso (assocNat (braid S R) (𝟙 S') (𝟙 R')) (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S' ≫ assoc (S ⊗ R) S' R') (whiskerRightIso (tensorIdRight (braid S R) S' R') (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      bhStepMirror₇Suffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bcSevenSuffix_eq` (lower module Region6f5c1c). -/
private theorem bcSevenSuffixMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorBCSeven R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S S' R') ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      whiskerRightIso (assocNat (braid S R) (𝟙 S') (𝟙 R')) (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S') ≪⊗≫
      whiskerLeftIso (assoc (S ⊗ R) S' R') (whiskerRightIso (tensorIdRight (braid S R) S' R') (assoc R S (S' ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S')) ≪⊗≫
      bcSevenSuffixMirror R R' S S' :=
  rfl

/-- The letterwise mirror of `bhStep₇Suffix_eq_core` (lower module Region6f5c1c). -/
private theorem bhStepMirror₇Suffix_eq_core (R R' S S' : B) :
    bhStepMirror₇Suffix R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S') (bcSevenSuffixMirror R R' S S') ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bhStepMirror₇Suffix, bcSevenSuffixMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bhStep₇_eq_core` (lower module Region6f5c1c). -/
theorem bhStepMirror₇_eq_core (R R' S S' : B) :
    cyclicShiftMirrorBHStep₇ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₁₆ R R' S S') (cyclicShiftMirrorBCSeven R R' S S') ≪⊗≫
      Iso.refl _ := by
  rw [bhStepMirror₇_eq_suffix, bcSevenSuffixMirror_eq, bhStepMirror₇Suffix_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bhStep₉Suffix` (lower module Region6f5c1c). -/
private def bhStepMirror₉Suffix (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (tensorIdRight (braid S S') R' R) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (assocNat (𝟙 S') (𝟙 S) (braid R' R)).symm (assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (tensorIdLeft S' S (braid R' R)) (assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) (whiskerRightIso ((assocUnit S' S (R ⊗ R')).symm) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (braidInterchange S R' S' R) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBHW₉ R R' S S')

/-- The letterwise mirror of `bcNineSuffix` (lower module Region6f5c1c). -/
private def bcNineSuffixMirror (R R' S S' : B) :=
  whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (tensorIdRight (braid S S') R' R) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocNat (𝟙 S') (𝟙 S) (braid R' R)).symm ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (tensorIdLeft S' S (braid R' R)) (assoc S' S (R ⊗ R'))) ≪⊗≫
    Iso.refl (cyclicShiftMirrorBCLeft₉ R R' S S')

/-- The letterwise mirror of `bhStep₉_eq_suffix` (lower module Region6f5c1c). -/
private theorem bhStepMirror₉_eq_suffix (R R' S S' : B) :
    cyclicShiftMirrorBHStep₉ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator S' S R' R) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S') (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
      bhStepMirror₉Suffix R R' S S' :=
  rfl

/-- The letterwise mirror of `bcNineSuffix_eq` (lower module Region6f5c1c). -/
private theorem bcNineSuffixMirror_eq (R R' S S' : B) :
    cyclicShiftMirrorBCNine R R' S S' = Iso.refl _ ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator S' S R' R) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S') (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)))) ≪⊗≫
      bcNineSuffixMirror R R' S S' :=
  rfl

/-- The letterwise mirror of `bhStep₉Suffix_eq_core` (lower module Region6f5c1c). -/
private theorem bhStepMirror₉Suffix_eq_core (R R' S S' : B) :
    bhStepMirror₉Suffix R R' S S' = Iso.refl _ ≪⊗≫
      whiskerRightIso (bcNineSuffixMirror R R' S S') (cyclicShiftMirrorBCTail₇ R R' S S') ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) (whiskerRightIso ((assocUnit S' S (R ⊗ R')).symm) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (braidInterchange S R' S' R) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bhStepMirror₉Suffix, bcNineSuffixMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The letterwise mirror of `bhStep₉_eq_core` (lower module Region6f5c1c). -/
theorem bhStepMirror₉_eq_core (R R' S S' : B) :
    cyclicShiftMirrorBHStep₉ R R' S S' = Iso.refl _ ≪⊗≫
      whiskerRightIso (cyclicShiftMirrorBCNine R R' S S') (cyclicShiftMirrorBCTail₇ R R' S S') ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) (whiskerRightIso ((assocUnit S' S (R ⊗ R')).symm) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
      whiskerLeftIso (cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (braidInterchange S R' S' R) (assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBHM R R' S S')) ≪⊗≫
      Iso.refl _ := by
  rw [bhStepMirror₉_eq_suffix, bcNineSuffixMirror_eq, bhStepMirror₉Suffix_eq_core]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

