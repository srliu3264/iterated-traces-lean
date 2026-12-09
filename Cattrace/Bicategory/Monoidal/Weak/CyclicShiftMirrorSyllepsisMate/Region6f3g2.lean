import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3h3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3GB

/-!
# Region 6f₃g₂ of the MIRROR mate identity: the Mᵐ-half after all four bricks — `Mᵐ₁₆`, Stage 2's final end form, and its inventory

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3g2` (md5 e08fdf43; generator `gen_region6f3ghg2_mirror.py`). The brick GBᵐ
(`gbLHSMirror_eq_frame : cyclicShiftMirrorGBLHS = cyclicShiftMirrorGBFrame`, Region6f3GBᵐ) is rewritten into `cyclicShiftMirrorMiddleM₁₅` (Region6f3gᵐ), where
`cyclicShiftMirrorGBLHS` occurs once. With FBᵐ, PBᵐ, PB'ᵐ and GBᵐ applied, `Mᵐ₁₆` is Stage 2's end form of the mirror's M-half. A plain transcription through the
Stage-2 atoms.

* `cyclicShiftMirrorMiddleM₁₆ : Wordᵐ₀ ≅ Wordᵐ₅`, `middleMMirror_eq₁₆` (one `rw`), `middleMMirror_eq_stage2' : cyclicShiftMirrorMiddleM = cyclicShiftMirrorMiddleM₁₆`;
* `cyclicShiftMirrorStage3GBF` (the GBᵐ block with the frame), `middleMMirror₁₆_blocks` (the inventory of `Mᵐ₁₆`; one `rw` on `middleMMirror₁₅_blocks`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Mᵐ₁₆`: `Mᵐ₁₅` with brick GBᵐ applied (`cyclicShiftMirrorGBFrame`) — Stage 2's end form of the Mᵐ-half. -/
def cyclicShiftMirrorMiddleM₁₆ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBFrame R R' S S') (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S)) (cyclicShiftMirrorPPart₄ R R' S S') ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGBFrame R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddleFP₂ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    Iso.refl _

/-- Brick GBᵐ applied: `cyclicShiftMirrorMiddleM₁₅ = cyclicShiftMirrorMiddleM₁₆` (`gbLHSMirror_eq_frame`). -/
theorem middleMMirror_eq₁₆ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁₅ R R' S S' = cyclicShiftMirrorMiddleM₁₆ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₁₅ cyclicShiftMirrorMiddleM₁₆
  rw [gbLHSMirror_eq_frame]

/-- Stage 2's end: `Xᵐ_M = Mᵐ₁₆`. -/
theorem middleMMirror_eq_stage2' (R R' S S' : B) : cyclicShiftMirrorMiddleM R R' S S' = cyclicShiftMirrorMiddleM₁₆ R R' S S' := by
  rw [middleMMirror_eq_stage2, middleMMirror_eq₁₆]

/-- The GBᵐ block with the frame in place of the LHS: frame-only (the mirror of CS's `cyclicShiftStage3GBF`). -/
def cyclicShiftMirrorStage3GBF (R R' S S' : B) :=
  whiskerLeftIso ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S ≫ braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGBFrame R R' S S')

/-- The inventory of `Mᵐ₁₆`: the eight blocks with `cyclicShiftMirrorStage3GBF` in place of `cyclicShiftMirrorStage3GB`. -/
theorem middleMMirror₁₆_blocks (R R' S S' : B) :
    cyclicShiftMirrorMiddleM₁₆ R R' S S' =
      Iso.refl _ ≪⊗≫ cyclicShiftMirrorStage3F₀ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftMirrorStage3GBF R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Ff R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₃ R R' S S' ≪⊗≫ cyclicShiftMirrorStage3Y₄ R R' S S' ≪⊗≫
        cyclicShiftMirrorStage3F₅ R R' S S' ≪⊗≫ Iso.refl _ := by
  rw [← middleMMirror_eq₁₆, middleMMirror₁₅_blocks]
  unfold cyclicShiftMirrorStage3GB cyclicShiftMirrorStage3GBF
  rw [gbLHSMirror_eq_frame]

end BraidedMonoidalBicategory
end Cattrace
