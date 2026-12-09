import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3PB
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FB

/-!
# Region 6f₃g: the M-half after the bricks PB and FB — `M₁₅`, and Stage 2's end `middleM_eq_stage2`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'''', §7.6). RB's brick PB
(`pbLHS_eq_frame : cyclicShiftPBLHS = cyclicShiftPBFrame`, Region6f3PB) and SU2's brick FB (`fPartKZ_eq_frame : cyclicShiftFPartKZ = cyclicShiftFPartFrame`,
Region6f3FB) are rewritten into `cyclicShiftMiddleM₁₄` (Region6f3f₄), where the two LHS occur once each — `cyclicShiftPBLHS` as the first cell,
`cyclicShiftFPartKZ` inside `cyclicShiftMiddleFP`. GB's brick (RB, `gbLHS_eq_frame`) follows in Region6f3g₂ as `M₁₆`.

* `cyclicShiftMiddleFP₂`, `middleFP_eq₂` (one `rw`); `cyclicShiftMiddleM₁₅ : Word₀ ≅ Word₅`, `middleM_eq₁₅` (two `rw`s);
* `middleM_eq_stage2 : cyclicShiftMiddleM = cyclicShiftMiddleM₁₅` — Stage 1 (`middleM_eq_stage1`) and the nine Stage 2 moves, by `rw`.

Mirror (BB) / Θ-half (CR): the same rewrites with their bricks.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The f'- and P-cells of `Y_M` with brick FB applied: `cyclicShiftFPartFrame` (SU2) in place of `cyclicShiftFPartKZ`. -/
def cyclicShiftMiddleFP₂ (R R' S S' : B) :
    ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ≅ assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S :=
  whiskerRightIso (cyclicShiftFPartFrame R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫ cyclicShiftMiddlePSide₅ R R' S S'

/-- Brick FB applied inside the f'/P-cells (`fPartKZ_eq_frame`). -/
theorem middleFP_eq₂ (R R' S S' : B) : cyclicShiftMiddleFP R R' S S' = cyclicShiftMiddleFP₂ R R' S S' := by
  unfold cyclicShiftMiddleFP cyclicShiftMiddleFP₂
  rw [fPartKZ_eq_frame]

/-- `M₁₅`: `M₁₄` with bricks PB (`cyclicShiftPBFrame`) and FB (`cyclicShiftFPartFrame`) applied; GB's LHS `cyclicShiftGBLHS` still in place. -/
def cyclicShiftMiddleM₁₅ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBFrame R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))) (cyclicShiftPPart₄ R R' S S') ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBLHS R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddleFP₂ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    Iso.refl _

/-- Bricks PB and FB applied: `cyclicShiftMiddleM₁₄ = cyclicShiftMiddleM₁₅` (`pbLHS_eq_frame`, `middleFP_eq₂`). -/
theorem middleM_eq₁₅ (R R' S S' : B) : cyclicShiftMiddleM₁₄ R R' S S' = cyclicShiftMiddleM₁₅ R R' S S' := by
  unfold cyclicShiftMiddleM₁₄ cyclicShiftMiddleM₁₅
  rw [pbLHS_eq_frame, middleFP_eq₂]

/-- Stage 2's end form of the M-half: `X_M = M₁₅` — Stage 1 (`middleM_eq_stage1`) and the moves P2.2a–P2.4d with the bricks PB, PB' (CR, inside `M₁₁`) and FB. -/
theorem middleM_eq_stage2 (R R' S S' : B) : cyclicShiftMiddleM R R' S S' = cyclicShiftMiddleM₁₅ R R' S S' := by
  rw [middleM_eq_stage1, middleM_eq₇, middleM_eq₈, middleM_eq₉, middleM_eq₁₀, middleM_eq₁₁, middleM_eq₁₂, middleM_eq₁₃, middleM_eq₁₄, middleM_eq₁₅]

end BraidedMonoidalBicategory
end Cattrace
