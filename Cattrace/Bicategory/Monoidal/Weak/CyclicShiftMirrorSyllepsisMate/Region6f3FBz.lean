import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f₃FBz of the MIRROR mate identity: slide_Zᵐ's letter preparation in units form (brick FBᵐ, sub-brick FB-Zᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18; the mirror of SU2's Region6f3FBz, by a different route).
`cyclicShiftMirrorSlideZPrep` (Region6f3cᵐ) opens the letter `b_{R',Zᵐ} ⊗ S` to `(a•_{R',S',R} ⊗ S) ⊙ (hexRTgt R' S' R ⊗ S) ⊙ (a•_{S',R,R'} ⊗ S)` by `μ_Zᵐ⁻¹ ⊗ S`,
two tensorators and `hexR R' S' R ⊗ S`. In units form it is: the right-whiskered unit `(whiskerRightEquivCounit (assocCounit R' S' R) S)⁻¹` inserted before the
letter, the right-whiskered counit `(whiskerRightEquivCounit (assocUnit S' R R').symm S)⁻¹` inverted after it, `tensorRightIso₃₃ (hexR R' S' R) S` on the three
middle letters, and the fusion `tensorRightComp₃ … S` of the result into `hexRTgt R' S' R ⊗ S`. SU2 proved the lower twin through Jump's `map₂_id_prod_*` kit
re-proved under the weak binder; the mirror needs no kit: `cyclicShiftMirrorSlideZLetter` IS `unitDressedLetter (assocCounit R' S' R).symm (braid R' (S' ⊗ R))
(assocUnit S' R R').symm`, so CR's landed `tensorRightComp₃_trWhisk_unitDressedLetter` (Region6f3PBpCore) gives `trWhisk μ_Zᵐ S` in units form at once, and
`map₂Iso_eq_tensorRightIso₃₃` (Region5wR) reads `trWhisk (hexR R' S' R) S` through the split-letter form.

* `trWhisk_slideZLetterMirror_eq_counits` — `tensorRightComp₃ a• hexRSrc a• S ≪≫ trWhisk μ_Zᵐ S` is the two right-whiskered unit cancellations on the split letters
  (CR's lemma at `η = ε•_{R',S',R}`, `b_{R',S'⊗R}`, `ε = η•_{S',R,R'}`; the tensorRight twin of `tlWhisk_slideZLetterMirror_eq_counits`);
* `slideZPrepMirror_eq_units` (FB-Zᵐ) — the units form.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The mirror slide's letter iso `μ_Zᵐ = cyclicShiftMirrorSlideZLetter`, right-whiskered by `S` after the fusion of its three letters, is the two
right-whiskered unit cancellations on the split letters (CR's `tensorRightComp₃_trWhisk_unitDressedLetter` at `η = ε•_{R',S',R}`, `b_{R',S'⊗R}`, `ε = η•_{S',R,R'}`). -/
theorem trWhisk_slideZLetterMirror_eq_counits (R R' S S' : B) :
    tensorRightComp₃ (assocInv R' S' R) (hexRSrc R' S' R) (assocInv S' R R') S ≪≫ trWhisk (cyclicShiftMirrorSlideZLetter R R' S') S =
      whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S)
          (whiskerRightIso (tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).symm (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' R) S)
          ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerLeftIso (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) (whiskerRightEquivCounit (assocUnit S' R R').symm S) ≪⊗≫
        Iso.refl _ :=
  tensorRightComp₃_trWhisk_unitDressedLetter (assocCounit R' S' R).symm (braid R' (S' ⊗ R)) (assocUnit S' R R').symm S

/-- `trWhisk (hexR R' S' R) S` through the split-letter form: unfuse `hexRSrc ⊗ S`, `tensorRightIso₃₃`, fuse `hexRTgt ⊗ S`. -/
theorem trWhisk_hexR_mirror_eq (R R' S' : B) (S : B) :
    trWhisk (hexR R' S' R) S =
      (tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).symm ≪≫ tensorRightIso₃₃ (hexR R' S' R) S ≪≫ tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S := by
  rw [show trWhisk (hexR R' S' R) S = (tensorFun B).map₂Iso (Iso.prod (hexR R' S' R) (Iso.refl (𝟙 S))) from rfl, map₂Iso_eq_tensorRightIso₃₃]

/-- **(FB-Zᵐ)** `cyclicShiftMirrorSlideZPrep` in units form: `(whiskerRightEquivCounit (assocCounit R' S' R) S)⁻¹` before the letter,
`(whiskerRightEquivCounit (assocUnit S' R R').symm S)⁻¹` after it, `tensorRightIso₃₃ (hexR R' S' R) S` on the three middle letters, then the fusion
`tensorRightComp₃ … S` into `hexRTgt R' S' R ⊗ S`. -/
theorem slideZPrepMirror_eq_units (R R' S S' : B) :
    cyclicShiftMirrorSlideZPrep R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' R) S).symm (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≪⊗≫
        whiskerLeftIso ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S))
          (whiskerRightEquivCounit (assocUnit S' R R').symm S).symm ≪⊗≫
        whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S)
          (whiskerRightIso (tensorRightIso₃₃ (hexR R' S' R) S) (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S)
          (whiskerRightIso (tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S) (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        Iso.refl _ := by
  have hμ : (trWhisk (cyclicShiftMirrorSlideZLetter R R' S') S).symm =
      (whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S)
          (whiskerRightIso (tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).symm (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S' R) S)
          ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
        whiskerLeftIso (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) (whiskerRightEquivCounit (assocUnit S' R R').symm S) ≪⊗≫
        Iso.refl _).symm ≪≫ tensorRightComp₃ (assocInv R' S' R) (hexRSrc R' S' R) (assocInv S' R R') S := by
    rw [← trWhisk_slideZLetterMirror_eq_counits, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hunf : (tensorRightComp (assocInv R' S' R) (hexRSrc R' S' R ≫ assocInv S' R R') S).symm ≪≫
      whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S)
        ((tensorRightComp (hexRSrc R' S' R) (assocInv S' R R') S).symm ≪≫ whiskerRightIso (trWhisk (hexR R' S' R) S) (assocInv S' R R' ⊗ₘ 𝟙 S)) =
      (tensorRightComp₃ (assocInv R' S' R) (hexRSrc R' S' R) (assocInv S' R R') S).symm ≪≫ whiskerLeftIso (assocInv R' S' R ⊗ₘ 𝟙 S) (whiskerRightIso (trWhisk (hexR R' S' R) S) (assocInv S' R R' ⊗ₘ 𝟙 S)) := by
    ext
    simp only [tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      Category.assoc, whiskerLeft_comp]
  unfold cyclicShiftMirrorSlideZPrep
  rw [hunf, hμ, trWhisk_hexR_mirror_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
  calc _ = 𝟙 (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ⊗≫ (𝟙 ((R' ⊗ (S' ⊗ R)) ⊗ S) ◁ ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivCounit (assocUnit S' R R').symm S).inv) ≫ (whiskerRightEquivCounit (assocCounit R' S' R) S).inv ▷ ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)))) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).hom ≫ (tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).inv) ▷ (assocInv S' R R' ⊗ₘ 𝟙 S)) ⊗≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((tensorRightIso₃₃ (hexR R' S' R) S).hom ▷ (assocInv S' R R' ⊗ₘ 𝟙 S)) ⊗≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).hom ▷ (assocInv S' R R' ⊗ₘ 𝟙 S)) ⊗≫ 𝟙 ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) := by
        bicategory
    _ = 𝟙 (braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ⊗≫ ((whiskerRightEquivCounit (assocCounit R' S' R) S).inv ▷ ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ≫ 𝟙 (((S' ⊗ R) ⊗ R') ⊗ S)) ≫ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (assoc R' S' R ⊗ₘ 𝟙 S)) ◁ ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivCounit (assocUnit S' R R').symm S).inv)) ⊗≫
        (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ (((tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).hom ≫ (tensorRightComp₃ (assoc R' S' R) (braid R' (S' ⊗ R)) (assoc S' R R') S).inv) ▷ (assocInv S' R R' ⊗ₘ 𝟙 S)) ⊗≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((tensorRightIso₃₃ (hexR R' S' R) S).hom ▷ (assocInv S' R R' ⊗ₘ 𝟙 S)) ⊗≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ◁ ((tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 R) (assoc S' R' R) (𝟙 S' ⊗ₘ braid R' R) S).hom ▷ (assocInv S' R R' ⊗ₘ 𝟙 S)) ⊗≫ 𝟙 ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ (hexRTgt R' S' R ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) := by
        rw [whisker_exchange (whiskerRightEquivCounit (assocCounit R' S' R) S).inv ((braid R' (S' ⊗ R) ⊗ₘ 𝟙 S) ◁ (whiskerRightEquivCounit (assocUnit S' R R').symm S).inv)]
    _ = _ := by
        simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
