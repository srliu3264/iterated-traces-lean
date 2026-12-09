import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3M2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a3N

/-!
# Region 6f₅a: the normal form of the P′-side of `M₁₆` — `cyclicShiftPPrimeNF`, `pPrime_eq_nf`

Region of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB2, 2026-12-02; Stage 3, HEAD block, CS's REMAINING_20261202 §2; the plan of
hand RB accepted by the designer: the four strand identities instead of a flat chain with boundary bricks). The `P'`-side of `M₁₆` is the first factor of `middleM₁₆_split`: the blocks `F₀` (brick PB's frame), `Y₁` (the un-kill of `S×R'`, `S×R` under
`S' ⊗ −` with the closing of `S' ⊗ hexRTgt S R' R`), `Y₂` (the merge `hexR⁻¹_{S,S',R'⊗R}`, then the four letter slides of `S`) and `GBF` (brick GB's
frame). Its normal form keeps the six moves `U(S,R')`, `U(S,R)`, `YBi(S;R',S')`, the two far moves, `YBi(S;R,S')` and no hexagon: the path's closing
of the block crossing `b_{S,S'⊗(R'⊗R)}` cancels against the opening of the slide block (brick `strandBlockCloseR_eq_Path`), the four letter slides
are LA's strand cells (Region6f5a1), and the un-kill of `S×R` passes into the type-A slide in block form (brick
`strandSlideAssocUnkill_eq_Block`).

* `pPrimeCore_eq_nf`: the core `cyclicShiftPPrimeCore R R' S S'` (Region6f5a2) is its normal form `cyclicShiftPPrimeCoreNF R R' S S'`
  (Region6f5a3N, fourteen named cells) — the two blocks of cells (`pPrimeCore_hom_eq_cells`, Region6f5a3; `pPrimeCoreNF_hom_eq_cells`,
  Region6f5a3N) differ in one pinned window, which the three moves of Region6f5a3M1–M2 rewrite.
* `cyclicShiftPPrimeNF R R' S S' : Word₀ ≅ v3`: the normal form whiskered by the letters of the f'-block and `a_{S,R',R⊗S'}`.
* `pPrime_eq_nf`: the first factor of `middleM₁₆_split` equals `cyclicShiftPPrimeNF R R' S S'`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The core of the `P'`-side is its normal form: the two blocks of cells (`pPrimeCore_hom_eq_cells`, `pPrimeCoreNF_hom_eq_cells`) differ in the
pinned window only, which the moves of Region6f5a3M1–M2 rewrite. -/
theorem pPrimeCore_eq_nf (R R' S S' : B) : cyclicShiftPPrimeCore R R' S S' = cyclicShiftPPrimeCoreNF R R' S S' := by
  ext
  rw [pPrimeCore_hom_eq_cells, pPrimeCoreNF_hom_eq_cells, (pPrimeCore_moves₁ R R' S S').trans ((pPrimeCore_moves₂ R R' S S'))]

/-- **The normal form of the `P'`-side of `M₁₆`**: `cyclicShiftPPrimeCoreNF` whiskered by the letters of the f'-block and `a_{S,R',R⊗S'}`. -/
def cyclicShiftPPrimeNF (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftV3 R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))
      (cyclicShiftPPrimeCoreNF R R' S S') ≪⊗≫
    Iso.refl _

/-- **Region 6f₅a.** The `P'`-side of `M₁₆` — the first factor of `middleM₁₆_split` — equals its normal form. -/
theorem pPrime_eq_nf (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ cyclicShiftStage3F₀ R R' S S' ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftStage3GBF R R' S S' : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftV3 R R' S S') =
      cyclicShiftPPrimeNF R R' S S' := by
  rw [pPrime_eq_core, pPrimeCore_eq_nf]
  rfl

end BraidedMonoidalBicategory
end Cattrace
