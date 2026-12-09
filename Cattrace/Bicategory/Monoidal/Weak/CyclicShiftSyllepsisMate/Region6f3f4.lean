import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3f3

/-!
# Region 6f₃f₄: the M-half, Stage 2, P2.4d — GB's LHS `cyclicShiftGBLHS` as one cell of `Y_M`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'''' GB). In `M₁₃` the f'-cells (`cyclicShiftFPartKZ`)
and the P-side (`cyclicShiftMiddlePSide₅`) sit between B2's frame cells and node F's second-stage opening of `g'`, `Front' ◁ blockBraidHalfRToWordR R' R S' S ▷ Back'`;
they act on the letters left of `Front'`, the opening on `blockBraidHalfR R' R S' S`. One iso-level interchange puts the opening first; `KitR²`'s closing block,
slide_W's tail, the unfusion, B2's frame cells inverted and the opening are then one cell, `cyclicShiftGBLHS`, RB's brick.

* `cyclicShiftPPart₄`, `cyclicShiftMiddleFP`, `cyclicShiftGBLHS` (GB's LHS); `middleM₁₃_regroup` (coherence);
* `cyclicShiftMiddleM₁₄ : Word₀ ≅ Word₅`, `middleM_eq₁₄` — PROVED. With FB (SU2), PB' (CR), PB and GB (RB) applied to `M₁₄`, Stage 2 is complete.

Mirror (BB) / Θ-half (CR): the same regrouping.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The `P'`-cells of `Y_M` before GB's cells: `P'`'s re-closing is `cyclicShiftPBLHS` (Region6f3e); then `A` and the left cells. -/
def cyclicShiftPPart₄ (R R' S S' : B) :
    (((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffixA R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftPPartLeft R R' S S') (((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫ Iso.refl _

/-- The f'- and P-cells of `Y_M` as one iso on the left factor: FB's LHS `cyclicShiftFPartKZ` (whiskered), then the P-side `cyclicShiftMiddlePSide₅` (CR's
Region6f3PBp, with brick PB' applied). -/
def cyclicShiftMiddleFP (R R' S S' : B) :
    ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ≅ assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S :=
  whiskerRightIso (cyclicShiftFPartKZ R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫ cyclicShiftMiddlePSide₅ R R' S S'

/-- GB's LHS: `KitR²`'s closing block, slide_W's tail, the unfusion, B2's two frame cells inverted, node F's second-stage opening of `g'` — from
`(hexSTgt R' R S' ⊗ S) ⊙ (a_{S',R',R} ⊗ S) ⊙ a_{S',W,S} ⊙ (S' ⊗ a_{R',R,S}) ⊙ (S' ⊗ hexSTgt R' R S) ⊙ (S' ⊗ a_{S,R',R}) ⊙ a•_{S',S,W}` to
`(a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S} ⊙ Front' ⊙ blockBraidWordR R' R S' S ⊙ Back'`. RB's brick `gbLHS_eq_frame` says it is a frame cell (DESIGN57 §7.5.D'''' GB):
the `hexS R' R S' ⊗ S` pair and the `S' ⊗ hexS R' R S` pair cancel inside, `pentVar₃ S' R' R S`'s two `a•` against the units, B2's round trips. -/
def cyclicShiftGBLHS (R R' S S' : B) :
    ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S ≫ ((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R) ≅ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≫ assoc S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftKitR2CloseCore R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftSlideWHexTail R R' S S') (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerRightIso (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ hexRTgt (R' ⊗ R) S' S) (blockBraidHalfRBackTailMate R R' S S').symm ≪⊗≫
    whiskerLeftIso (assocInv R' R S' ⊗ₘ 𝟙 S) (whiskerRightIso (blockBraidAssocFrontHalfRHead R R' S S').symm (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `M₁₃` regrouped: `P'`'s re-closing, the `P'`-cells before GB, GB's cells in context, then the f'/P-cells and `g'`'s opening as a composable pair
(`cyclicShiftGFrame₁`, `cyclicShiftGFrame₂` unfolded; coherence). -/
theorem middleM₁₃_regroup (R R' S S' : B) :
    cyclicShiftMiddleM₁₃ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBLHS R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
        whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))) (cyclicShiftPPart₄ R R' S S') ≪⊗≫
        whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ≫ assoc S' (R' ⊗ R) S) (whiskerRightIso (cyclicShiftKitR2CloseCore R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))) (whiskerRightIso (whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftSlideWHexTail R R' S S')) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))) (whiskerRightIso (whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (tensorRightComp (assocInv R' R S') (braid (R' ⊗ R) S') S).symm) (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ hexRTgt (R' ⊗ R) S' S) (blockBraidHalfRBackTailMate R R' S S').symm ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (blockBraidAssocFrontHalfRHead R R' S S').symm (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
        (whiskerRightIso (cyclicShiftMiddleFP R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪≫
          whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S)))) ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftMiddleM₁₃ cyclicShiftPPart₃ cyclicShiftPPart₄ cyclicShiftMiddleFP cyclicShiftGFrame₁ cyclicShiftGFrame₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `M₁₄`: `M₁₃` with GB's LHS `cyclicShiftGBLHS` as one cell, before the f'- and P-cells. -/
def cyclicShiftMiddleM₁₄ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftPBLHS R R' S S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))) (cyclicShiftPPart₄ R R' S S') ≪⊗≫
    whiskerLeftIso (((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) ≫ braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBLHS R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddleFP R R' S S') (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.4d: `cyclicShiftMiddleM₁₃ = cyclicShiftMiddleM₁₄` (`middleM₁₃_regroup`, one iso-level interchange of `g'`'s opening with the f'/P-cells, coherence). -/
theorem middleM_eq₁₄ (R R' S S' : B) : cyclicShiftMiddleM₁₃ R R' S S' = cyclicShiftMiddleM₁₄ R R' S S' := by
  rw [middleM₁₃_regroup, ← whiskerIso_exchange_left_right]
  unfold cyclicShiftMiddleM₁₄ cyclicShiftGBLHS
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
