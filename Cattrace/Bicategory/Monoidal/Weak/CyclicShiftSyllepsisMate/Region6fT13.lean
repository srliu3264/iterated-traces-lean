import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT12
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PBpCore

/-!
# Region 6f, Θ-half, Stage 2, brick KSΘR (pair 5) — the un-kill's closing of `R ⊗ b_{R',V}` against slide_V's preparation

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 5, "fusions + units only"; the
twin of brick KSΘL, Region6fT10, on the un-kill side). After Region6fT12 the cut `cyclicShiftKSThetaRSlide` — `K_R`'s cells (5)⁻¹, (2)⁻¹ closing the three
letters `R ⊗ hexRTgt R' S' S` to `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ b_{R',V})`, then slide_V's preparation opening `R ⊗ b_{R',V}` again to `(R ⊗ a•_{R',S',S}) ⊙
(R ⊗ hexRTgt R' S' S) ⊙ (R ⊗ a•_{S',S,R'})` — is one cell of `X_Θ`'s tail. It equals the fusion of the three letters into `R ⊗ hexRTgt R' S' S` followed by the
unit `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ a•_{R',S',S})` inserted before it (`(whiskerLeftEquivCounit R (assocUnit R' S' S).symm)⁻¹`): no hexagon.

* `cyclicShiftKSThetaRFrame`, `ksThetaR_core : cyclicShiftKSThetaRSlide = cyclicShiftKSThetaRFrame` (hT = the left zigzag solved for
  `(R ⊗ a) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S))⁻¹`; BB's `tensorLeftComp₃_tlWhisk_unitDressedLetter`, `Iso.symm_symm_eq`,
  `map₂Iso_eq_tensorLeftIso₃₃`; six-form calc with one `whisker_exchange`);
* `cyclicShiftMiddleTailΘ₄`, `middleΘ_tail₄`; `cyclicShiftMiddleΘ₁₀ := cyclicShiftMiddleHeadΘ₉ ≪≫ cyclicShiftMiddleTailΘ₄`, `middleΘ_eq₁₀ :
  cyclicShiftMiddleΘ₉ = cyclicShiftMiddleΘ₁₀` — PROVED. `Y_Θ` after pairs 3 (grouped), 1, 2, 5 and with pair 4's LHS as one cell is `cyclicShiftMiddleΘ₁₀`.

Next: pair 6 (GBΘ): slide_V's tail against `blockBraidHalfLToWordL R' R S' S`'s `tensorRightIso₃₃ (hexR R' S' S) R`. Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The frame side of brick KSΘR: the three letters fused into `R ⊗ hexRTgt R' S' S`, the unit `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ a•_{R',S',S})` inserted before —
fusions and units only, no hexagon. -/
def cyclicShiftKSThetaRFrame (R R' S S' : B) :
    ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≅ (𝟙 R ⊗ₘ assoc R' S' S) ≫ ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)) (𝟙 R ⊗ₘ assocInv S' S R') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (assocUnit R' S' S).symm).symm ((𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **KSΘR core (pair 5).** The slide side equals the frame side: BB's `tensorLeftComp₃_tlWhisk_unitDressedLetter` at `μ_V = unitDressedLetter
(assocCounit R' S' S).symm b_{R',V} (assocUnit S' S R').symm` (rfl) reads slide_V's preparation as the two whiskered cancellations between fusions;
`map₂Iso_eq_tensorLeftIso₃₃` reads `tlWhisk R (hexR R' S' S)` as the `₃₃` between fusions; `K_R`'s unit (2)⁻¹ cancels the second cancellation
(`Iso.hom_inv_id`); the left zigzag `whiskerLeftEquiv_assocUnit_assocCounit_left R R' S' S` turns the first, under `(R ⊗ a_{R',S',S}) ◁`, into the unit
insertion `(R ⊗ a_{R',S',S}) ⊙ (R ⊗ a•_{R',S',S})` before it, which one interchange moves past the `₃₃⁻¹ ; ₃₃` pair; that pair cancels. -/
theorem ksThetaR_core (R R' S S' : B) : cyclicShiftKSThetaRSlide R R' S S' = cyclicShiftKSThetaRFrame R R' S S' := by
  have hU : (whiskerLeftEquivUnit R (assocUnit R' S' S)).hom = (whiskerLeftEquivCounit R (assocUnit R' S' S).symm).inv := by
    rw [whiskerLeftEquivCounit_symm_eq]; rfl
  have hT : (𝟙 R ⊗ₘ assoc R' S' S) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (whiskerLeftEquivCounit R (assocUnit R' S' S).symm).inv ▷ (𝟙 R ⊗ₘ assoc R' S' S) ≫
        (α_ (𝟙 R ⊗ₘ assoc R' S' S) (𝟙 R ⊗ₘ assocInv R' S' S) (𝟙 R ⊗ₘ assoc R' S' S)).hom := by
    have h := whiskerLeftEquiv_assocUnit_assocCounit_left R R' S' S
    rw [hU] at h
    calc (𝟙 R ⊗ₘ assoc R' S' S) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).inv
        = ((ρ_ _).hom ≫ (λ_ _).inv ≫
            ((whiskerLeftEquivCounit R (assocUnit R' S' S).symm).inv ▷ (𝟙 R ⊗ₘ assoc R' S' S) ≫
              (α_ (𝟙 R ⊗ₘ assoc R' S' S) (𝟙 R ⊗ₘ assocInv R' S' S) (𝟙 R ⊗ₘ assoc R' S' S)).hom ≫
              (𝟙 R ⊗ₘ assoc R' S' S) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).hom)) ≫
            (𝟙 R ⊗ₘ assoc R' S' S) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).inv := by
          rw [h]; simp
      _ = _ := by simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  unfold cyclicShiftKSThetaRSlide cyclicShiftKSThetaRFrame cyclicShiftSlideVPrep cyclicShiftKillThetaROpenRV
  have hμ : cyclicShiftThetaSlideVLetter R' S S' =
      unitDressedLetter (assocCounit R' S' S).symm (braid R' (S' ⊗ S)) (assocUnit S' S R').symm := rfl
  rw [hμ]
  have hP : (tlWhisk R (unitDressedLetter (assocCounit R' S' S).symm (braid R' (S' ⊗ S)) (assocUnit S' S R').symm)).symm ≪≫
      (tensorLeftComp R (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R')).symm ≪≫
      whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) ((tensorLeftComp R (hexRSrc R' S' S) (assocInv S' S R')).symm ≪≫
        whiskerRightIso (tlWhisk R (hexR R' S' S)) (𝟙 R ⊗ₘ assocInv S' S R')) =
      (tensorLeftComp₃ R (assocInv R' S' S) (assoc R' S' S ≫ braid R' (S' ⊗ S) ≫ assoc S' S R') (assocInv S' S R') ≪≫
        tlWhisk R (unitDressedLetter (assocCounit R' S' S).symm (braid R' (S' ⊗ S)) (assocUnit S' S R').symm)).symm ≪≫
      whiskerLeftIso (𝟙 R ⊗ₘ assocInv R' S' S) (whiskerRightIso (tlWhisk R (hexR R' S' S)) (𝟙 R ⊗ₘ assocInv S' S R')) := by
    ext
    simp [tensorLeftComp₃]
  rw [hP, tensorLeftComp₃_tlWhisk_unitDressedLetter, Iso.symm_symm_eq,
    show tlWhisk R (hexR R' S' S) = (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) (hexR R' S' S)) from rfl, map₂Iso_eq_tensorLeftIso₃₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, tensorLeftComp₃, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫ (tensorLeftIso₃₃ R (hexR R' S' S)).inv ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫
        ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S))) ◁ ((whiskerLeftEquivCounit R (assocUnit S' S R').symm).hom ≫ (whiskerLeftEquivCounit R (assocUnit S' S R').symm).inv) ⊗≫
        ((𝟙 R ⊗ₘ assoc R' S' S) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).inv) ▷ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assoc R' S' S) ◁ ((𝟙 R ⊗ₘ assocInv R' S' S) ◁ ((((𝟙 R ⊗ₘ assoc R' S' S) ◁ (tensorLeftComp R (braid R' (S' ⊗ S)) (assoc S' S R')).hom) ≫ ((tensorLeftComp R (assoc R' S' S) (braid R' (S' ⊗ S) ≫ assoc S' S R')).hom ≫ (tensorLeftComp R (assoc R' S' S) (braid R' (S' ⊗ S) ≫ assoc S' S R')).inv) ≫ ((𝟙 R ⊗ₘ assoc R' S' S) ◁ (tensorLeftComp R (braid R' (S' ⊗ S)) (assoc S' S R')).inv)) ▷ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫
        (𝟙 R ⊗ₘ assoc R' S' S) ◁ ((𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((tensorLeftIso₃₃ R (hexR R' S' S)).hom ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).hom ≫ (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).hom) ▷ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) := by
        bicategory
    _ = 𝟙 (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫ (tensorLeftIso₃₃ R (hexR R' S' S)).inv ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫
        ((𝟙 R ⊗ₘ assoc R' S' S) ◁ (whiskerLeftEquivCounit R (assocCounit R' S' S)).inv) ▷ ((𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫
        (𝟙 R ⊗ₘ assoc R' S' S) ◁ ((𝟙 R ⊗ₘ assocInv R' S' S) ◁ (((tensorLeftIso₃₃ R (hexR R' S' S)).hom ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).hom ≫ (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).hom) ▷ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) := by
        simp only [Iso.hom_inv_id, Category.id_comp, whiskerLeft_hom_inv, whiskerLeft_id, id_whiskerRight]
        bicategory
    _ = 𝟙 (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫ (tensorLeftIso₃₃ R (hexR R' S' S)).inv ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫
        ((whiskerLeftEquivCounit R (assocUnit R' S' S).symm).inv ▷ (((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc S' S R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ◁ (((tensorLeftIso₃₃ R (hexR R' S' S)).hom ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).hom ≫ (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).hom) ▷ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) := by
        rw [hT]; bicategory
    _ = 𝟙 (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫ (tensorLeftIso₃₃ R (hexR R' S' S)).inv ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫
        (𝟙 (R ⊗ ((R' ⊗ S') ⊗ S)) ◁ (((tensorLeftIso₃₃ R (hexR R' S' S)).hom ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).hom ≫ (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).hom) ▷ (𝟙 R ⊗ₘ assocInv S' S R')) ≫ (whiskerLeftEquivCounit R (assocUnit R' S' S).symm).inv ▷ ((𝟙 R ⊗ₘ ((braid R' S' ⊗ₘ 𝟙 S) ≫ assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R'))) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) := by
        rw [whisker_exchange]
    _ = 𝟙 (((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫ ((tensorLeftIso₃₃ R (hexR R' S' S)).inv ≫ (tensorLeftIso₃₃ R (hexR R' S' S)).hom) ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫ ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ◁ (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).hom) ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫ (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).hom ▷ (𝟙 R ⊗ₘ assocInv S' S R') ⊗≫
        (whiskerLeftEquivCounit R (assocUnit R' S' S).symm).inv ▷ ((𝟙 R ⊗ₘ ((braid R' S' ⊗ₘ 𝟙 S) ≫ assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ⊗≫ 𝟙 ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ hexRTgt R' S' S) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

/-- `X_Θ`'s tail after brick KSΘR: the frame side `cyclicShiftKSThetaRFrame` in place of the slide side. -/
def cyclicShiftMiddleTailΘ₄ (R R' S S' : B) :
    cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (cyclicShiftThetaTailRight₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaPBpLHS R R' S S') ((assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S ≫ blockBraidHalfL R' R S' S ≫ blockBraidBack R' R S' S))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S))
      (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfLToWordL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- Brick KSΘR (pair 5) is `ksThetaR_core`: `cyclicShiftMiddleTailΘ₃ = cyclicShiftMiddleTailΘ₄`. -/
theorem middleΘ_tail₄ (R R' S S' : B) : cyclicShiftMiddleTailΘ₃ R R' S S' = cyclicShiftMiddleTailΘ₄ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₃ cyclicShiftMiddleTailΘ₄
  rw [ksThetaR_core]

/-- `X_Θ¹⁰`: `X_Θ⁹` after pair 5 (KSΘR). -/
def cyclicShiftMiddleΘ₁₀ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₄ R R' S S'

/-- `X_Θ⁹ = X_Θ¹⁰`. -/
theorem middleΘ_eq₁₀ (R R' S S' : B) : cyclicShiftMiddleΘ₉ R R' S S' = cyclicShiftMiddleΘ₁₀ R R' S S' := by
  unfold cyclicShiftMiddleΘ₉ cyclicShiftMiddleΘ₁₀
  rw [middleΘ_tail₄]

end BraidedMonoidalBicategory
end Cattrace
