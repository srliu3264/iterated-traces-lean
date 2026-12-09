import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT12
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PBpCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesMirror

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 2, brick KSΘRᵐ (pair 5) — the un-kill's closing of `b_{Vᵐ,R'} ⊗ R` against slide_Vᵐ's preparation

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT13` (md5 659f42ca; generator `gen_region6fT13_mirror.py`; the twin of brick KSΘLᵐ, Region6fT10ᵐ,
on the un-kill side). After Region6fT12ᵐ the cut `cyclicShiftMirrorKSThetaRSlide` — `K_Rᵐ`'s cells (5)⁻¹, (2)⁻¹ closing the three letters `hexSTgt S S' R' ⊗ R` to
`(a•_{S,S',R'} ⊗ R) ⊙ (b_{Vᵐ,R'} ⊗ R)` (`Vᵐ = S ⊗ S'`), then slide_Vᵐ's preparation opening `b_{Vᵐ,R'} ⊗ R` again to `(a_{S,S',R'} ⊗ R) ⊙ (hexSTgt S S' R' ⊗ R) ⊙ (a_{R',S,S'} ⊗ R)` —
is one cell of `Xᵐ_Θ`'s tail. It equals the fusion of the three letters into `hexSTgt S S' R' ⊗ R` followed by the unit `(a•_{S,S',R'} ⊙ a_{S,S',R'}) ⊗ R` inserted before it
(`(whiskerRightEquivCounit (assocCounit S S' R') R)⁻¹`): no hexagon.

* `cyclicShiftMirrorKSThetaRFrame`, `ksThetaRMirror_core : cyclicShiftMirrorKSThetaRSlide = cyclicShiftMirrorKSThetaRFrame` (hT = the zigzag
  `whiskerLeftEquiv_assocUnit_assocCounit_left_mirror R R' S' S` solved for `(a•_{S,S',R'} ⊗ R) ◁ (whiskerRightEquivCounit η⁻¹_{S,S',R'} R)⁻¹`; CR's right-slot lemma
  `tensorRightComp₃_trWhisk_unitDressedLetter`, `map₂Iso_eq_tensorRightIso₃₃`; the six-form calc with one `whisker_exchange`);
* `cyclicShiftMirrorMiddleTailΘ₄`, `middleThetaMirror_tail₄`; `cyclicShiftMirrorMiddleΘ₁₀ := cyclicShiftMirrorMiddleHeadΘ₉ ≪≫ cyclicShiftMirrorMiddleTailΘ₄`,
  `middleThetaMirror_eq₁₀ : cyclicShiftMirrorMiddleΘ₉ = cyclicShiftMirrorMiddleΘ₁₀` — PROVED.

Dictionary of this module: the slot swap of Region6fT10ᵐ on the V side (unit ↔ counit: CR's `assocUnit R' S' S ↦ (assocCounit S S' R').symm`, `assocCounit R' S' S ↦
(assocUnit S S' R').symm`); two consequences in the proof text: the mirror's counit `assocCounit S S' R'` is not syntactically a `.symm`, so hU applies
`whiskerRightEquivCounit_symm_eq` to `(assocCounit S S' R').symm` and cleans with `Iso.symm_symm_eq`, and the `Iso.symm_symm_eq` rewrite of CR's main proof is not needed
(the dressed letter's unit is `assocUnit S S' R'` itself).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The frame side of brick KSΘRᵐ: the three letters fused into `hexSTgt S S' R' ⊗ R`, the unit `(a•_{S,S',R'} ⊙ a_{S,S',R'}) ⊗ R` inserted before —
fusions and units only, no hexagon. The mirror of CR's `cyclicShiftKSThetaRFrame`. -/
def cyclicShiftMirrorKSThetaRFrame (R R' S S' : B) :
    (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≅ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R) (assoc R' S S' ⊗ₘ 𝟙 R) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit S S' R') R).symm ((hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **KSΘRᵐ core (pair 5).** The slide side equals the frame side: CR's right-slot lemma `tensorRightComp₃_trWhisk_unitDressedLetter` at `μ_Vᵐ = unitDressedLetter
(assocUnit S S' R') b_{Vᵐ,R'} (assocCounit R' S S')` (rfl) reads slide_Vᵐ's preparation as the two whiskered cancellations between fusions; `map₂Iso_eq_tensorRightIso₃₃`
reads `trWhisk (hexS S S' R') R` as the `₃₃` between fusions; `K_Rᵐ`'s unit (2)⁻¹ cancels the second cancellation (`Iso.hom_inv_id`); the zigzag
`whiskerLeftEquiv_assocUnit_assocCounit_left_mirror R R' S' S` turns the first, under `(a•_{S,S',R'} ⊗ R) ◁`, into the unit insertion `(a•_{S,S',R'} ⊙ a_{S,S',R'}) ⊗ R`
before it, which one interchange moves past the `₃₃⁻¹ ; ₃₃` pair; that pair cancels. -/
theorem ksThetaRMirror_core (R R' S S' : B) : cyclicShiftMirrorKSThetaRSlide R R' S S' = cyclicShiftMirrorKSThetaRFrame R R' S S' := by
  have hU : (whiskerRightEquivUnit (assocCounit S S' R').symm R).hom = (whiskerRightEquivCounit (assocCounit S S' R') R).inv := by
    have h0 := whiskerRightEquivCounit_symm_eq (assocCounit S S' R').symm R
    rw [Iso.symm_symm_eq] at h0
    rw [h0]; rfl
  have hT : (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit S S' R').symm R).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (whiskerRightEquivCounit (assocCounit S S' R') R).inv ▷ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫
        (α_ (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc S S' R' ⊗ₘ 𝟙 R) (assocInv S S' R' ⊗ₘ 𝟙 R)).hom := by
    have h := whiskerLeftEquiv_assocUnit_assocCounit_left_mirror R R' S' S
    rw [hU] at h
    calc (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit S S' R').symm R).inv
        = ((ρ_ _).hom ≫ (λ_ _).inv ≫
            ((whiskerRightEquivCounit (assocCounit S S' R') R).inv ▷ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫
              (α_ (assocInv S S' R' ⊗ₘ 𝟙 R) (assoc S S' R' ⊗ₘ 𝟙 R) (assocInv S S' R' ⊗ₘ 𝟙 R)).hom ≫
              (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit S S' R').symm R).hom)) ≫
            (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit S S' R').symm R).inv := by
          rw [h]; simp
      _ = _ := by simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  unfold cyclicShiftMirrorKSThetaRSlide cyclicShiftMirrorKSThetaRFrame cyclicShiftMirrorSlideVPrep cyclicShiftMirrorKillThetaROpenRV
  have hμ : cyclicShiftMirrorThetaSlideVLetter R' S S' =
      unitDressedLetter (assocUnit S S' R') (braid (S ⊗ S') R') (assocCounit R' S S') := rfl
  rw [hμ]
  have hP : (trWhisk (unitDressedLetter (assocUnit S S' R') (braid (S ⊗ S') R') (assocCounit R' S S')) R).symm ≪≫
      (tensorRightComp (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S') R).symm ≪≫
      whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) ((tensorRightComp (hexSSrc S S' R') (assoc R' S S') R).symm ≪≫
        whiskerRightIso (trWhisk (hexS S S' R') R) (assoc R' S S' ⊗ₘ 𝟙 R)) =
      (tensorRightComp₃ (assoc S S' R') (assocInv S S' R' ≫ braid (S ⊗ S') R' ≫ assocInv R' S S') (assoc R' S S') R ≪≫
        trWhisk (unitDressedLetter (assocUnit S S' R') (braid (S ⊗ S') R') (assocCounit R' S S')) R).symm ≪≫
      whiskerLeftIso (assoc S S' R' ⊗ₘ 𝟙 R) (whiskerRightIso (trWhisk (hexS S S' R') R) (assoc R' S S' ⊗ₘ 𝟙 R)) := by
    ext
    simp [tensorRightComp₃]
  rw [hP, tensorRightComp₃_trWhisk_unitDressedLetter,
    show trWhisk (hexS S S' R') R = (tensorFun B).map₂Iso (Iso.prod (hexS S S' R') (Iso.refl (𝟙 R))) from rfl, map₂Iso_eq_tensorRightIso₃₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, tensorRightComp₃, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫ (tensorRightIso₃₃ (hexS S S' R') R).inv ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫
        ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit (assocCounit R' S S') R).hom ≫ (whiskerRightEquivCounit (assocCounit R' S S') R).inv) ⊗≫
        ((assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit S S' R').symm R).inv) ▷ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ ((assoc S S' R' ⊗ₘ 𝟙 R) ◁ ((((assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid (S ⊗ S') R') (assocInv R' S S') R).hom) ≫ ((tensorRightComp (assocInv S S' R') (braid (S ⊗ S') R' ≫ assocInv R' S S') R).hom ≫ (tensorRightComp (assocInv S S' R') (braid (S ⊗ S') R' ≫ assocInv R' S S') R).inv) ≫ ((assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid (S ⊗ S') R') (assocInv R' S S') R).inv)) ▷ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫
        (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ ((assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((tensorRightIso₃₃ (hexS S S' R') R).hom ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).hom ≫ (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).hom) ▷ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = 𝟙 ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫ (tensorRightIso₃₃ (hexS S S' R') R).inv ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫
        ((assocInv S S' R' ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocUnit S S' R').symm R).inv) ▷ ((braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv S S' R' ⊗ₘ 𝟙 R) ◁ ((assoc S S' R' ⊗ₘ 𝟙 R) ◁ (((tensorRightIso₃₃ (hexS S S' R') R).hom ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).hom ≫ (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).hom) ▷ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) := by
        simp only [Iso.hom_inv_id, Category.id_comp, whiskerLeft_hom_inv, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫ (tensorRightIso₃₃ (hexS S S' R') R).inv ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫
        ((whiskerRightEquivCounit (assocCounit S S' R') R).inv ▷ (((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ◁ (((tensorRightIso₃₃ (hexS S S' R') R).hom ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).hom ≫ (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).hom) ▷ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) := by
        rw [hT]; bicategory
    _ = 𝟙 ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫ (tensorRightIso₃₃ (hexS S S' R') R).inv ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫
        (𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ◁ (((tensorRightIso₃₃ (hexS S S' R') R).hom ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).hom ≫ (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).hom) ▷ (assoc R' S S' ⊗ₘ 𝟙 R)) ≫ (whiskerRightEquivCounit (assocCounit S S' R') R).inv ▷ ((((𝟙 S ⊗ₘ braid S' R') ≫ assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R))) ⊗≫ 𝟙 ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ ((braid S R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫ ((tensorRightIso₃₃ (hexS S S' R') R).inv ≫ (tensorRightIso₃₃ (hexS S S' R') R).hom) ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫ (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).hom) ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫ (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).hom ▷ (assoc R' S S' ⊗ₘ 𝟙 R) ⊗≫
        (whiskerRightEquivCounit (assocCounit S S' R') R).inv ▷ ((((𝟙 S ⊗ₘ braid S' R') ≫ assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (hexSTgt S S' R' ⊗ₘ 𝟙 R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

/-- `Xᵐ_Θ`'s tail after brick KSΘRᵐ: the frame side `cyclicShiftMirrorKSThetaRFrame` in place of the slide side. -/
def cyclicShiftMirrorMiddleTailΘ₄ (R R' S S' : B) :
    cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorKillThetaRRest₂ R R' S S').symm ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorKSThetaRFrame R R' S S') ((braid (R' ⊗ (S ⊗ S')) R) ≫ (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaTailRight₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaPBpLHS R R' S S') ((assocInv S S' (R ⊗ R')) ≫ (blockBraidFront S S' R R' ≫ blockBraidHalfR S S' R R' ≫ blockBraidBack S S' R R'))) ≪⊗≫
    whiskerLeftIso ((assocInv (R' ⊗ S) S' R) ≫ strandBlockWord R' S S' R ≫ (assocInv S S' (R ⊗ R')))
      (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfRToWordR S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

/-- Brick KSΘRᵐ (pair 5) is `ksThetaRMirror_core`: `cyclicShiftMirrorMiddleTailΘ₃ = cyclicShiftMirrorMiddleTailΘ₄`. -/
theorem middleThetaMirror_tail₄ (R R' S S' : B) : cyclicShiftMirrorMiddleTailΘ₃ R R' S S' = cyclicShiftMirrorMiddleTailΘ₄ R R' S S' := by
  unfold cyclicShiftMirrorMiddleTailΘ₃ cyclicShiftMirrorMiddleTailΘ₄
  rw [ksThetaRMirror_core]

/-- `Xᵐ_Θ¹⁰`: `Xᵐ_Θ⁹` after pair 5 (KSΘRᵐ). -/
def cyclicShiftMirrorMiddleΘ₁₀ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  cyclicShiftMirrorMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMirrorMiddleTailΘ₄ R R' S S'

/-- `Xᵐ_Θ⁹ = Xᵐ_Θ¹⁰`. -/
theorem middleThetaMirror_eq₁₀ (R R' S S' : B) : cyclicShiftMirrorMiddleΘ₉ R R' S S' = cyclicShiftMirrorMiddleΘ₁₀ R R' S S' := by
  unfold cyclicShiftMirrorMiddleΘ₉ cyclicShiftMirrorMiddleΘ₁₀
  rw [middleThetaMirror_tail₄]

end BraidedMonoidalBicategory
end Cattrace
