import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2

/-!
# Region 6f₃, Stage 2, brick PB' (P-side, P2.5c) — the slide side replaced by the frame side in `Y_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.5.D''', brick PB'). After CS's Region6f3d₂ the
P-side of `Y_M` has slide_Z's tail next to `blockStrandHalfToWord`'s opening as the ONE cell `cyclicShiftPBrickPSlide R R' S S'` (Region6f3PBpCore), under
`(a_{R,S',S⊗R'} ⊙ (R ⊗ (S' ⊗ b_{S,R'})) ⊙ (R ⊗ a•_{S',R',S}) ⊙ a•_{R,S'⊗R',S}) ◁ − ▷ a_{R'⊗R,S',S}`. `pBrickP_core` replaces it by the frame side
`cyclicShiftPBrickPFrame R R' S S'`: the two right-whiskered unit cancellations `whiskerRightEquivCounit ε_{R,S',R'} S`, `whiskerRightEquivCounit η⁻¹_{R',R,S'} S`
on the outer frames — no hexagon, no `L5`, no `pentRev` in the cut. Nothing else in `M₁₀` touches that cell, so the rewrite is one `rw`.

* `cyclicShiftMiddlePSide₅` — `cyclicShiftMiddlePSide₄` with `cyclicShiftPBrickPSlide` replaced by `cyclicShiftPBrickPFrame`; `middlePSide₄_eq₅` (`pBrickP_core`);
* `cyclicShiftMiddleM₁₁ : Word₀ ≅ Word₅` — `M₁₀` with `cyclicShiftMiddlePSide₅`; `middleM_eq₁₁ : cyclicShiftMiddleM₁₀ = cyclicShiftMiddleM₁₁` — PROVED.

Mirror (BB): the same replacement at the mirrored letters, by the mirror core. Θ-half (CR): PB'Θ, the role swap, by `tensorRightComp₃_trWhisk_unitDressedLetter`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The P-side cells after slide_Z's preparation with brick PB' applied: `cyclicShiftMiddlePSide₄` with its `cyclicShiftPBrickPSlide` cell replaced by
the frame side `cyclicShiftPBrickPFrame` (the two right-whiskered unit cancellations on the outer frames). -/
def cyclicShiftMiddlePSide₅ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') ≫ (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZMid R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftPSideLeft R R' S S') (((assoc R S' R' ⊗ₘ 𝟙 S) ≫ (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftPBrickPFrame R R' S S') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- Brick PB' in `Y_M`'s P-side: `cyclicShiftMiddlePSide₄ = cyclicShiftMiddlePSide₅` (`pBrickP_core`). -/
theorem middlePSide₄_eq₅ (R R' S S' : B) : cyclicShiftMiddlePSide₄ R R' S S' = cyclicShiftMiddlePSide₅ R R' S S' := by
  unfold cyclicShiftMiddlePSide₄ cyclicShiftMiddlePSide₅
  rw [pBrickP_core]

/-- `M₁₁`: `M₁₀` with brick PB' applied on the P-side — `cyclicShiftPBrickPFrame` in place of `cyclicShiftPBrickPSlide`. -/
def cyclicShiftMiddleM₁₁ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPartKZ R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide₅ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

/-- P2.5c: `cyclicShiftMiddleM₁₀ = cyclicShiftMiddleM₁₁` (`middlePSide₄_eq₅`). -/
theorem middleM_eq₁₁ (R R' S S' : B) : cyclicShiftMiddleM₁₀ R R' S S' = cyclicShiftMiddleM₁₁ R R' S S' := by
  unfold cyclicShiftMiddleM₁₀ cyclicShiftMiddleM₁₁
  rw [middlePSide₄_eq₅]

end BraidedMonoidalBicategory
end Cattrace
