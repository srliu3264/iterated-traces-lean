import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2f

/-!
# Region 6f₂g of the MIRROR mate identity: the Mᵐ-half, Stage 1, move S1.4bᵐ — the g'ᵐ-openings cancel; Stage 1 complete

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2g` (md5 f63d2c8b; generator `gen_region6f2g_mirror.py`). After S1.4aᵐ the g'ᵐ-closing
`(blockBraidFramedIso' ≪≫ Front' ◁ blockBraidFramedToHalfL' ▷ Back')⁻¹` sits just before `O₅ᵐ`'s g'ᵐ-opening
`blockBraidFramedIso' ≪≫ Front' ◁ (blockBraidFramedToHalfL' ≪≫ blockBraidHalfLToWordL') ▷ Back'`: the two pairs cancel, and of `O₅ᵐ`'s g'ᵐ-part only the
second stage `Front' ◁ blockBraidHalfLToWordL' ▷ Back'` remains.

* `cyclicShiftMirrorMiddleM₆ : Word₀ᵐ ≅ Word₅ᵐ` — `Yᵐ_M`, the explicit middle at the end of Stage 1: the second-stage re-closings of `f'ᵐ` and `P'ᵐ`
  (`Front ◁ blockBraidHalfLToWordL⁻¹ ▷ Back`, `a• ◁ strandBlockNestedRest⁻¹ ▷ a•`), the packaged B1ᵐ cell `cyclicShiftMirrorHalfLToHex`, `Λᵐ_R`'s core without
  `NestedFirst` and without B2ᵐ's closing (`cyclicShiftMirrorLambdaRCore₄RestPre`), the packaged B2ᵐ units `cyclicShiftMirrorGUnits`, the Pᵐ-side
  (`cyclicShiftMirrorMiddlePSide`: `Λᵐ_L`'s core without B5ᵐ's closing, B5ᵐ's units inverted, `strandBlockHexToHalf`, `strandBlockHalfToWord`), and the second stage of `g'ᵐ`;
* `middleMMirror_eq₆ : cyclicShiftMirrorMiddleM₅ = cyclicShiftMirrorMiddleM₆` — PROVED;
* `middleMMirror_eq_stage1 : cyclicShiftMirrorMiddleM = cyclicShiftMirrorMiddleM₆` — the six Stage-1 moves.

Dictionary of this module: the Region-6a–6c and F/G atoms at `(R, R', S, S')`, with the two packages of the mirror Regions 6f2c/6f2f in place of CS's four frame
cells (B1's Head/Tail, B2's GFrame₁/GFrame₂); the cancellation `hFT` at `(S, S', R, R')` with `blockBraidFramedToHalfL`; the `rw` line transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Xᵐ_M` after S1.4b = `Yᵐ_M`, the explicit middle of Stage 1: of `O₅ᵐ`'s g'ᵐ-opening only the second stage `Front' ◁ HalfLToWordL' ▷ Back'` remains. -/
def cyclicShiftMirrorMiddleM₆ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R))) (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorHalfLToHex R R' S S') (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄RestPre R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorGUnits R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddlePSide R R' S S') (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) (whiskerLeftIso (blockBraidFront S S' R R') (whiskerRightIso (blockBraidHalfLToWordL S S' R R') (blockBraidBack S S' R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.4bᵐ: `blockBraidFramedIso'⁻¹ ; blockBraidFramedIso'` and `blockBraidFramedToHalfL'⁻¹ ; blockBraidFramedToHalfL'` cancel between the g'ᵐ-closing and `O₅ᵐ`'s g'ᵐ-opening. -/
theorem middleMMirror_eq₆ (R R' S S' : B) : cyclicShiftMirrorMiddleM₅ R R' S S' = cyclicShiftMirrorMiddleM₆ R R' S S' := by
  have hFT : (blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').inv ▷ blockBraidBack S S' R R') ≫ (blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').hom ▷ blockBraidBack S S' R R') = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  unfold cyclicShiftMirrorMiddleM₅ cyclicShiftMirrorMiddleM₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, blockBraidOpenL]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorGUnits R R' S S').hom ⊗≫ (cyclicShiftMirrorMiddlePSide R R' S S').hom ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ (((blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').inv ▷ blockBraidBack S S' R R') ≫ ((blockBraidFramedIso S S' R R').inv ≫ (blockBraidFramedIso S S' R R').hom) ≫ (blockBraidFront S S' R R' ◁ (blockBraidFramedToHalfL S S' R R').hom ▷ blockBraidBack S S' R R')) ≫ (blockBraidFront S S' R R' ◁ (blockBraidHalfLToWordL S S' R R').hom ▷ blockBraidBack S S' R R')) ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorGUnits R R' S S').hom ⊗≫ (cyclicShiftMirrorMiddlePSide R R' S S').hom ▷ (blockBraidFront S S' R R' ≫ blockBraidHalfL S S' R R' ≫ blockBraidBack S S' R R') ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R')) ◁ (blockBraidFront S S' R R' ◁ (blockBraidHalfLToWordL S S' R R').hom ▷ blockBraidBack S S' R R') ⊗≫ 𝟙 (cyclicShiftMirrorOpenWord₅ R R' S S') := by rw [Iso.inv_hom_id, Category.id_comp, hFT, Category.id_comp]
    _ = _ := by bicategory

/-- Stage 1 of the Mᵐ-half: `Xᵐ_M = Yᵐ_M` (`cyclicShiftMirrorMiddleM₆`). -/
theorem middleMMirror_eq_stage1 (R R' S S' : B) : cyclicShiftMirrorMiddleM R R' S S' = cyclicShiftMirrorMiddleM₆ R R' S S' := by
  rw [middleMMirror_eq₁, middleMMirror_eq₂, middleMMirror_eq₃, middleMMirror_eq₄, middleMMirror_eq₅, middleMMirror_eq₆]

end BraidedMonoidalBicategory
end Cattrace
