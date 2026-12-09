import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT15

/-!
# Region 6f, Θ-half, Stage 2, brick GBΘ (pair 6) — slide_V's tail against `g'`'s `tensorRightIso₃₃ (hexR R' S' S) R`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''Θ, pair 6 — "the PB' pattern with `hexR`";
the twin of Region6f3PBpCore/Region6f3PBp on the Θ tail). After Region6fT15 the cut `cyclicShiftGBThetaSlide` — slide_V's tail (to `b_{R',V} ⊗ R`), B4's unit
`η_{S',S,R'} ⊗ R` (the right frame), `(pentVar₄ R' S' S R)⁻¹` on `a•_{R',V,R}` (the left frame `a_{R',S',S} ⊗ R` among its four letters), then
`blockBraidHalfLToWordL R' R S' S`'s `tensorRightIso₃₃ (hexR R' S' S) R` — is one cell of `X_Θ`'s tail. It equals `(pentVar₄ R' S' S R)⁻¹` followed by the
cancellation of its `a_{R',S',S} ⊗ R` against the slide's `a•_{R',S',S} ⊗ R` by `whiskerRightEquivCounit (assocUnit R' S' S).symm R`: no hexagon remains on
`b_{R',V} ⊗ R`. Differences from PB': the letter is `μ_V = unitDressedLetter (assocCounit R' S' S).symm b_{R',V} (assocUnit S' S R').symm` (counit and unit in
the other roles, so `Iso.symm_symm_eq` and the LEFT zigzag enter), one frame is produced by `pentVar₄⁻¹` inside the cut (two interchanges carry it), the other
by B4's unit; CR's generic `tensorRightComp₃_trWhisk_unitDressedLetter` applies as is.

* `gbTheta_core : cyclicShiftGBThetaSlide = cyclicShiftGBThetaFrame`;
* `cyclicShiftMiddleTailΘ₉`, `middleΘ_tail₉`; `cyclicShiftMiddleΘ₁₂ := cyclicShiftMiddleHeadΘ₉ ≪≫ cyclicShiftMiddleTailΘ₉`, `middleΘ_eq₁₂`;
* `middleΘ_eq_stage2 : cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₁₂` — PROVED. `Y_Θ` after the Θ-side Stage 2 (bricks 1, 2, 5, 6 applied; pair 3's LHS
  `cyclicShiftThetaFPartK` and pair 4's LHS `cyclicShiftThetaPBpLHS` as single cells for SU2's and RB's bricks).

Mirror (BB): the same at the mirrored letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
open scoped CategoryTheory.Prod
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- **GBΘ core (pair 6).** The slide side equals the frame side: `map₂Iso_eq_tensorRightIso₃₃ (hexR R' S' S)` reads `(trWhisk (hexR R' S' S) R)⁻¹`
as the `₃₃` inverted between fusions; `tensorRightComp₃_trWhisk_unitDressedLetter` at `μ_V = unitDressedLetter (assocCounit R' S' S).symm b_{R',V}
(assocUnit S' S R').symm` (rfl) reads `trWhisk μ_V R` after the fusions as the two right-whiskered cancellations; B4's unit `η_{S',S,R'} ⊗ R` cancels the second
(`Iso.inv_hom_id`); `(pentVar₄ R' S' S R)⁻¹` passes the remaining cells (two interchanges), the left zigzag `whiskerRightEquiv_assocUnit_assocCounit_left R' S' S R`
turns the first cancellation, under `(a_{R',S',S} ⊗ R) ◁`, into `whiskerRightEquivCounit (assocUnit R' S' S).symm R ▷ …`, one more interchange moves it past the
`₃₃⁻¹`, and the `₃₃⁻¹ ; ₃₃` pair cancels. -/
theorem gbTheta_core (R R' S S' : B) : cyclicShiftGBThetaSlide R R' S S' = cyclicShiftGBThetaFrame R R' S S' := by
  have hμ : cyclicShiftThetaSlideVLetter R' S S' =
      unitDressedLetter (assocCounit R' S' S).symm (braid R' (S' ⊗ S)) (assocUnit S' S R').symm := rfl
  have hL2 : (trWhisk (hexR R' S' S) R).symm =
      (tensorRightComp₃ (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).symm ≪≫
        (tensorRightIso₃₃ (hexR R' S' S) R).symm ≪≫ tensorRightComp₃ (assoc R' S' S) (braid R' (S' ⊗ S)) (assoc S' S R') R := by
    rw [show trWhisk (hexR R' S' S) R = (tensorFun B).map₂Iso (Iso.prod (hexR R' S' S) (Iso.refl (𝟙 R))) from rfl,
      map₂Iso_eq_tensorRightIso₃₃, Iso.trans_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]
  unfold cyclicShiftGBThetaSlide cyclicShiftGBThetaFrame cyclicShiftSlideVTail
  rw [hμ, hL2, tensorRightComp₃_trWhisk_unitDressedLetter, Iso.symm_symm_eq, whiskerRightEquivCounit_symm_eq, whiskerRightEquivCounit_symm_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, tensorRightComp₃, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hT : (assoc R' S' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S' S) R).hom =
      (α_ (assoc R' S' S ⊗ₘ 𝟙 R) (assocInv R' S' S ⊗ₘ 𝟙 R) (assoc R' S' S ⊗ₘ 𝟙 R)).inv ≫ (whiskerRightEquivUnit (assocUnit R' S' S) R).inv ▷ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ (λ_ (assoc R' S' S ⊗ₘ 𝟙 R)).hom ≫ (ρ_ (assoc R' S' S ⊗ₘ 𝟙 R)).inv := by
    have h := whiskerRightEquiv_assocUnit_assocCounit_left R' S' S R
    calc (assoc R' S' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S' S) R).hom
        = (α_ (assoc R' S' S ⊗ₘ 𝟙 R) (assocInv R' S' S ⊗ₘ 𝟙 R) (assoc R' S' S ⊗ₘ 𝟙 R)).inv ≫ (whiskerRightEquivUnit (assocUnit R' S' S) R).inv ▷ (assoc R' S' S ⊗ₘ 𝟙 R) ≫
            ((whiskerRightEquivUnit (assocUnit R' S' S) R).hom ▷ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ (α_ (assoc R' S' S ⊗ₘ 𝟙 R) (assocInv R' S' S ⊗ₘ 𝟙 R) (assoc R' S' S ⊗ₘ 𝟙 R)).hom ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S' S) R).hom) := by
          simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
      _ = _ := by rw [h]
  calc _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ (((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).hom) ≫ ((tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).hom ≫ (tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R).inv) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ◁ (tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R).inv)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ ((((assoc R' S' S ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' (S' ⊗ S)) (assoc S' S R') R).hom) ≫ ((tensorRightComp (assoc R' S' S) (braid R' (S' ⊗ S) ≫ assoc S' S R') R).hom ≫ (tensorRightComp (assoc R' S' S) (braid R' (S' ⊗ S) ≫ assoc S' S R') R).inv) ≫ ((assoc R' S' S ⊗ₘ 𝟙 R) ◁ (tensorRightComp (braid R' (S' ⊗ S)) (assoc S' S R') R).inv)) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((whiskerRightEquivCounit (assocCounit R' S' S) R).hom ▷ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ◁ ((whiskerRightEquivUnit (assocUnit S' S R') R).inv ≫ (whiskerRightEquivUnit (assocUnit S' S R') R).hom)) ⊗≫
        (pentVar₄ R' S' S R).inv ▷ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((assocInv R' (S' ⊗ S) R) ◁ ((whiskerRightEquivCounit (assocCounit R' S' S) R).hom ▷ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≫ (pentVar₄ R' S' S R).inv ▷ (𝟙 ((R' ⊗ (S' ⊗ S)) ⊗ R) ≫ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        simp only [Iso.hom_inv_id, Iso.inv_hom_id, Category.id_comp, Category.comp_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_id,
          id_whiskerRight]
        bicategory
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        (assocInv R' (S' ⊗ S) R) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((pentVar₄ R' S' S R).inv ▷ (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) ≫ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) ◁ ((whiskerRightEquivCounit (assocCounit R' S' S) R).hom ▷ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        ((assocInv R' (S' ⊗ S) R) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≫ (pentVar₄ R' S' S R).inv ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((assoc R' S' S ⊗ₘ 𝟙 R) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ (((assoc R' S' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S' S) R).hom) ▷ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫
        ((pentVar₄ R' S' S R).inv ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) ◁ ((assocInv R' S' S ⊗ₘ 𝟙 R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ (((assoc R' S' S ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (assocCounit R' S' S) R).hom) ▷ ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ (pentVar₄ R' S' S R).inv ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((((assoc R' S' S ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (whiskerRightEquivUnit (assocUnit R' S' S) R).inv ▷ (((assoc R' S' S ⊗ₘ 𝟙 R) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        rw [hT]; bicategory
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ (pentVar₄ R' S' S R).inv ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ (((whiskerRightEquivUnit (assocUnit R' S' S) R).inv ▷ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ 𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).inv ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((tensorRightIso₃₃ (hexR R' S' S) R).hom ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        rw [whisker_exchange]
    _ = 𝟙 ((assocInv R' (S' ⊗ S) R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ (pentVar₄ R' S' S R).inv ▷ ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ ((whiskerRightEquivUnit (assocUnit R' S' S) R).inv ▷ ((((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ⊗≫
        ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ◁ (((tensorRightIso₃₃ (hexR R' S' S) R).inv ≫ (tensorRightIso₃₃ (hexR R' S' S) R).hom) ▷ (assocInv S' S R' ⊗ₘ 𝟙 R)) ⊗≫ 𝟙 (((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

/-- `X_Θ`'s tail after brick GBΘ: the frame side `cyclicShiftGBThetaFrame` in place of the slide side. -/
def cyclicShiftMiddleTailΘ₉ (R R' S S' : B) : cyclicShiftMid S S' R R' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftKillThetaRRest₂ R R' S S').symm ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)))) (whiskerRightIso (cyclicShiftKSThetaRFrame R R' S S') ((braid R ((S' ⊗ S) ⊗ R')) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ ((𝟙 R ⊗ₘ assoc S' S R') ≫ ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ≫ (𝟙 R ⊗ₘ assoc R' S' S))) (whiskerRightIso (cyclicShiftSlideVMid R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₁ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaTailLeft₂ R R' S S') (((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≫ (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) (whiskerRightIso (cyclicShiftGBThetaFrame R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ braid R (S' ⊗ S))) ≫ ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R) ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((assoc R S' (S ⊗ R')) ≫ blockStrandWord R S' S R' ≫ (assoc (R' ⊗ R) S' S) ≫ (blockBraidFront R' R S' S) ≫ (assoc R' (R ⊗ S') S))
      (whiskerRightIso (tensorLeftIso₃₃ R' (hexR R S' S)) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ (((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R)) ≫ (assoc S' (S ⊗ R') R) ≫ (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- Brick GBΘ (pair 6) is `gbTheta_core`: `cyclicShiftMiddleTailΘ₈ = cyclicShiftMiddleTailΘ₉`. -/
theorem middleΘ_tail₉ (R R' S S' : B) : cyclicShiftMiddleTailΘ₈ R R' S S' = cyclicShiftMiddleTailΘ₉ R R' S S' := by
  unfold cyclicShiftMiddleTailΘ₈ cyclicShiftMiddleTailΘ₉
  rw [gbTheta_core]

/-- `X_Θ¹²`: `X_Θ¹¹` after pair 6 (GBΘ) — `Y_Θ` after the Θ-side bricks 1, 2, 5, 6, with pair 3's LHS `cyclicShiftThetaFPartK` (SU2's brick
`thetaFPartK_eq_frame`) and pair 4's LHS `cyclicShiftThetaPBpLHS` (RB's brick PB'Θ) as single cells. -/
def cyclicShiftMiddleΘ₁₂ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  cyclicShiftMiddleHeadΘ₉ R R' S S' ≪≫ cyclicShiftMiddleTailΘ₉ R R' S S'

/-- `X_Θ¹¹ = X_Θ¹²`. -/
theorem middleΘ_eq₁₂ (R R' S S' : B) : cyclicShiftMiddleΘ₁₁ R R' S S' = cyclicShiftMiddleΘ₁₂ R R' S S' := by
  unfold cyclicShiftMiddleΘ₁₁ cyclicShiftMiddleΘ₁₂
  rw [middleΘ_tail₉]

/-- The Θ-half's Stage 2 so far: `cyclicShiftMiddleΘ = cyclicShiftMiddleΘ₁₂` (Stage 1, then pairs 3 grouped, 1, 2, the tail regrouped, 5, pair 6's cut, 6). -/
theorem middleΘ_eq_stage2 (R R' S S' : B) : cyclicShiftMiddleΘ R R' S S' = cyclicShiftMiddleΘ₁₂ R R' S S' := by
  rw [middleΘ_eq_stage1, middleΘ_eq₆, middleΘ_eq₇, middleΘ_eq₈, middleΘ_eq₉, middleΘ_eq₁₀, middleΘ_eq₁₁, middleΘ_eq₁₂]

end BraidedMonoidalBicategory
end Cattrace
