import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5b

/-!
# Region 6e₅ of the MIRROR mate identity: `Mᵐ₅ = Mᵐ₆` — slide_Wᵐ and R8ᵐ fused (N2ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5` (landing 3344357, md5 17aca1ee) through the dictionary
(`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`; generator `gen_region6e5_mirror.py`). In `Λᵐ_R`'s core (`cyclicShiftMirrorLambdaRCore`, the mirror
Region6e2) the last four cells are slide_Wᵐ = `braidNat (b_{S',Wᵐ}) (𝟙 S)` (whiskered by `a_{S',R,R'} ⊗ S` on the left and by RESTᵐ =
`a•_{S,Wᵐ,S'} ⊙ (b_{S,Wᵐ} ⊗ S') ⊙ a_{Wᵐ,S,S'}` on the right), `S⁻¹_{S,S',Wᵐ}`, `ε_{Wᵐ,S,S'}` and R8ᵐ = `braidNat (a_{S',R,R'}) (𝟙 S)`. R8ᵐ acts on the first two
letters `(a ⊗ S) ⊙ b_{S'⊗Wᵐ,S}`, `S⁻¹ ; ε` on the letters to their right: one interchange moves R8ᵐ before them, where it meets slide_Wᵐ, and N2ᵐ
(`braidNat_comp_id_weak (a_{S',R,R'} ≫ b_{S',Wᵐ}) (𝟙 S)`, the mirror Region6e5a — the moving strand `S` in the SECOND argument) fuses the two slides into
the slide of the composite letter `(a_{S',R,R'} ⊙ b_{S',Wᵐ}) ⊗ S` between the tensorators `tensorRightComp a b S` and `(tensorLeftComp S a b).symm`.

* `cyclicShiftMirrorSlideWTail` — the four cells, verbatim (so that `cyclicShiftMirrorLambdaRCore = prefix ≪⊗≫ cyclicShiftMirrorSlideWTail` by `rfl`);
* `cyclicShiftMirrorSlideWFused` — the fused slide (whiskered by RESTᵐ), then `S⁻¹_{S,S',Wᵐ}`, `ε_{Wᵐ,S,S'}` whiskered on the left by `b_{S'⊗Wᵐ,S} ⊙ (a ⊗ S)`-type words;
* `cyclicShiftMirrorSlideWTail_eq` — PROVED: N2ᵐ, the two tensorator round trips, one pinned interchange, coherence;
* `cyclicShiftMirrorLambdaRCore₁`, `lambdaRMirrorCore_eq₁` — the core with the fused tail (`rfl` up to the tail);
* `cyclicShiftMirrorMateStrand₃` (= `Mᵐ₆`), `mateStrandMirror_eq₃ : cyclicShiftMirrorMateStrand₂ = cyclicShiftMirrorMateStrand₃` — PROVED (`rw`).

Dictionary of this module: the Region-6a–6c atoms; `braidNat (𝟙 S) g ↦ braidNat gᵐ (𝟙 S)` (the slot exchange, Region 5t/6e5a), hence
`tensorLeftComp S a b ↦ tensorRightComp aᵐ bᵐ S`, `tensorRightComp a b S ↦ tensorLeftComp S aᵐ bᵐ`, `braidNat_id_comp_weak ↦ braidNat_comp_id_weak`;
whiskering sides and composition order unchanged, so the tactic lines (the simp sets with `hom_inv_whiskerRight_assoc`/`whiskerLeft_hom_inv`, the pinned
`whisker_exchange`, the coherence steps) transcribe. Not a transcription: nothing beyond the slot exchange above.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of `cyclicShiftMirrorLambdaRCore` (its last four cells, verbatim): slide_Wᵐ, `S⁻¹_{S,S',Wᵐ}`, `ε_{Wᵐ,S,S'}`, R8ᵐ. -/
def cyclicShiftMirrorSlideWTail (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S))
      (whiskerRightIso (braidNat (braid S' (R ⊗ R')) (𝟙 S))
        (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ braid (S' ⊗ (R ⊗ R')) S)
      (whiskerRightIso (hexS S S' (R ⊗ R')).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ braid (S' ⊗ (R ⊗ R')) S ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))
      (assocCounit (R ⊗ R') S S') ≪⊗≫
    (whiskerRightIso (braidNat (assoc S' R R') (𝟙 S)) (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- The same tail with R8ᵐ moved before `S⁻¹ ; ε` and fused with slide_Wᵐ (N2ᵐ) into the slide of `(a_{S',R,R'} ⊙ b_{S',Wᵐ}) ⊗ S`
between the tensorators `tensorRightComp`, `tensorLeftComp`. -/
def cyclicShiftMirrorSlideWFused (R R' S S' : B) :
    (assoc S' R R' ⊗ₘ 𝟙 S) ≫ (((braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ braid ((R ⊗ R') ⊗ S') S) ≫ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorRightComp (assoc S' R R') (braid S' (R ⊗ R')) S) (braid ((R ⊗ R') ⊗ S') S) ≪⊗≫
      braidNat (assoc S' R R' ≫ braid S' (R ⊗ R')) (𝟙 S) ≪⊗≫
      whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S) (tensorLeftComp S (assoc S' R R') (braid S' (R ⊗ R'))).symm)
      (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) (whiskerRightIso (hexS S S' (R ⊗ R')).symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) (assocCounit (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- N2ᵐ (`braidNat_comp_id_weak`, the mirror Region6e5a) for the fused slide, then the exchange of R8ᵐ (on `a_{S',R,R'} ⊗ S`, `b_{S'⊗Wᵐ,S}`) past
`S⁻¹_{S,S',Wᵐ} ; ε_{Wᵐ,S,S'}` (on the letters to their right). -/
theorem cyclicShiftMirrorSlideWTail_eq (R R' S S' : B) :
    cyclicShiftMirrorSlideWTail R R' S S' = cyclicShiftMirrorSlideWFused R R' S S' := by
  ext
  simp only [cyclicShiftMirrorSlideWTail, cyclicShiftMirrorSlideWFused, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [braidNat_comp_id_weak]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, squarePaste_hom, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv]
  calc _ = (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (braidNat (braid S' (R ⊗ R')) (𝟙 S)).hom ▷ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ braid (S' ⊗ (R ⊗ R')) S) ◁ ((hexS S S' (R ⊗ R')).inv ▷ assoc (R ⊗ R') S S' ⊗≫ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) ◁ (assocCounit (R ⊗ R') S S').hom) ≫ (braidNat (assoc S' R R') (𝟙 S)).hom ▷ ((assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) ≫ 𝟙 _)) ⊗≫ 𝟙 _ := by bicategory
    _ = (assoc S' R R' ⊗ₘ 𝟙 S) ◁ (braidNat (braid S' (R ⊗ R')) (𝟙 S)).hom ▷ (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ⊗≫
        ((braidNat (assoc S' R R') (𝟙 S)).hom ▷ (((𝟙 S ⊗ₘ braid S' (R ⊗ R')) ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') ≫ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((hexS S S' (R ⊗ R')).inv ▷ assoc (R ⊗ R') S S' ⊗≫ (assocInv S S' (R ⊗ R') ≫ braid (S ⊗ S') (R ⊗ R')) ◁ (assocCounit (R ⊗ R') S S').hom)) ⊗≫ 𝟙 _ := by rw [whisker_exchange (braidNat (assoc S' R R') (𝟙 S)).hom]
    _ = _ := by bicategory

/-- `Λᵐ_R`'s core with its tail fused (`cyclicShiftMirrorSlideWFused`). -/
def cyclicShiftMirrorLambdaRCore₁ (R R' S S' : B) :
    strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (syllepsisHexSStrandsWR R R' S S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R R') S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexS R R' S) S').symm (((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit S (R ⊗ R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S)
      (whiskerRightIso (hexS (R ⊗ R') S' S).symm
        (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm
        (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫
          assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S)
      (whiskerRightIso (assocCounit S (R ⊗ R') S') (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorSlideWFused R R' S S'

/-- `cyclicShiftMirrorLambdaRCore` is `cyclicShiftMirrorLambdaRCore₁` up to its tail (`cyclicShiftMirrorSlideWTail_eq`); the rest is `rfl`. -/
theorem lambdaRMirrorCore_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore R R' S S' = cyclicShiftMirrorLambdaRCore₁ R R' S S' := by
  rw [cyclicShiftMirrorLambdaRCore₁, ← cyclicShiftMirrorSlideWTail_eq]
  rfl

/-- `Mᵐ₆`: `Mᵐ₅` with `Λᵐ_R`'s core replaced by `cyclicShiftMirrorLambdaRCore₁` (slide_Wᵐ and R8ᵐ fused). -/
def cyclicShiftMirrorMateStrand₃ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirrorFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorOpenF R R' S S') (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Mᵐ₅ = Mᵐ₆`. -/
theorem mateStrandMirror_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorMateStrand₂ R R' S S' = cyclicShiftMirrorMateStrand₃ R R' S S' := by
  unfold cyclicShiftMirrorMateStrand₂ cyclicShiftMirrorMateStrand₃
  rw [lambdaRMirrorCore_eq₁]

end BraidedMonoidalBicategory
end Cattrace
