import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3f4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3PB
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f3FB

/-!
# Region 6f₃g of the MIRROR mate identity: the Mᵐ-half after the bricks PBᵐ and FBᵐ — `Mᵐ₁₅`, and Stage 2's end `middleMMirror_eq_stage2`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3g` (md5 650f5f2e; generator `gen_region6f3ghg2_mirror.py`). The brick PBᵐ
(`pbLHSMirror_eq_frame : cyclicShiftMirrorPBLHS = cyclicShiftMirrorPBFrame`, Region6f3PBᵐ) and the brick FBᵐ (`fPartKZMirror_eq_frame : cyclicShiftMirrorFPartKZ =
cyclicShiftMirrorFPartFrame`, Region6f3FBᵐ) are rewritten into `cyclicShiftMirrorMiddleM₁₄` (Region6f3f₄ᵐ), where the two LHS occur once each. GBᵐ's brick
(`gbLHSMirror_eq_frame`, Region6f3GBᵐ) follows in Region6f3g₂ᵐ as `Mᵐ₁₆`. A plain transcription of CS's module through the Stage-2 atoms: the mirror has the same
four bricks and the same rewrite chain.

* `cyclicShiftMirrorMiddleFP₂`, `middleFPMirror_eq₂` (one `rw`); `cyclicShiftMirrorMiddleM₁₅ : Wordᵐ₀ ≅ Wordᵐ₅`, `middleMMirror_eq₁₅` (two `rw`s);
* `middleMMirror_eq_stage2 : cyclicShiftMirrorMiddleM = cyclicShiftMirrorMiddleM₁₅` — Stage 1 (`middleMMirror_eq_stage1`) and the nine Stage 2 moves, by `rw`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The f'ᵐ- and Pᵐ-cells of `Yᵐ_M` with brick FBᵐ applied: `cyclicShiftMirrorFPartFrame` (Region6f3FBᵐ) in place of `cyclicShiftMirrorFPartKZ`. -/
def cyclicShiftMirrorMiddleFP₂ (R R' S S' : B) :
    ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ≅ assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') :=
  whiskerRightIso (cyclicShiftMirrorFPartFrame R R' S S') ((braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫ cyclicShiftMirrorMiddlePSide₅ R R' S S'

/-- Brick FBᵐ applied inside the f'ᵐ/Pᵐ-cells (`fPartKZMirror_eq_frame`). -/
theorem middleFPMirror_eq₂ (R R' S S' : B) : cyclicShiftMirrorMiddleFP R R' S S' = cyclicShiftMirrorMiddleFP₂ R R' S S' := by
  unfold cyclicShiftMirrorMiddleFP cyclicShiftMirrorMiddleFP₂
  rw [fPartKZMirror_eq_frame]

/-- `Mᵐ₁₅`: `Mᵐ₁₄` with bricks PBᵐ (`cyclicShiftMirrorPBFrame`) and FBᵐ (`cyclicShiftMirrorFPartFrame`) applied; GBᵐ's LHS `cyclicShiftMirrorGBLHS` still in place. -/
def cyclicShiftMirrorMiddleM₁₅ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (cyclicShiftMirrorPBFrame R R' S S') (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S)) (cyclicShiftMirrorPPart₄ R R' S S') ≪⊗≫
    whiskerLeftIso (((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ≫ braid ((S' ⊗ R) ⊗ R') S) (cyclicShiftMirrorGBLHS R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorMiddleFP₂ R R' S S') (blockBraidFront S S' R R' ≫ blockBraidWordL S S' R R' ≫ blockBraidBack S S' R R') ≪⊗≫
    Iso.refl _

/-- Bricks PBᵐ and FBᵐ applied: `cyclicShiftMirrorMiddleM₁₄ = cyclicShiftMirrorMiddleM₁₅` (`pbLHSMirror_eq_frame`, `middleFPMirror_eq₂`). -/
theorem middleMMirror_eq₁₅ (R R' S S' : B) : cyclicShiftMirrorMiddleM₁₄ R R' S S' = cyclicShiftMirrorMiddleM₁₅ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₁₄ cyclicShiftMirrorMiddleM₁₅
  rw [pbLHSMirror_eq_frame, middleFPMirror_eq₂]

/-- Stage 2's end form of the Mᵐ-half: `Xᵐ_M = Mᵐ₁₅` — Stage 1 (`middleMMirror_eq_stage1`) and the moves P2.2aᵐ–P2.4dᵐ with the bricks PBᵐ, PB'ᵐ (inside `Mᵐ₁₁`) and FBᵐ. -/
theorem middleMMirror_eq_stage2 (R R' S S' : B) : cyclicShiftMirrorMiddleM R R' S S' = cyclicShiftMirrorMiddleM₁₅ R R' S S' := by
  rw [middleMMirror_eq_stage1, middleMMirror_eq₇, middleMMirror_eq₈, middleMMirror_eq₉, middleMMirror_eq₁₀, middleMMirror_eq₁₁, middleMMirror_eq₁₂, middleMMirror_eq₁₃, middleMMirror_eq₁₄, middleMMirror_eq₁₅]

end BraidedMonoidalBicategory
end Cattrace
