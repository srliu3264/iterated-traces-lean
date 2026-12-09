import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2f

/-!
# Region 6f₂g: the M-half, Stage 1, move S1.4b — the g'-openings cancel; Stage 1 complete

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). After S1.4a the g'-closing
`(blockBraidFramedIso' ≪≫ Front' ◁ blockBraidFramedToHalfR' ▷ Back')⁻¹` sits just before `O₅`'s g'-opening
`blockBraidFramedIso' ≪≫ Front' ◁ (blockBraidFramedToHalfR' ≪≫ blockBraidHalfRToWordR') ▷ Back'`: the two pairs cancel, and of `O₅`'s g'-part only the
second stage `Front' ◁ blockBraidHalfRToWordR' ▷ Back'` remains.

* `cyclicShiftMiddleM₆ : Word₀ ≅ Word₅` — `Y_M`, the explicit middle at the end of Stage 1: the second-stage re-closings of `f'` and `P'`
  (`Front ◁ blockBraidHalfRToWordR⁻¹ ▷ Back`, `a ◁ blockStrandNestedRest⁻¹ ▷ a`), B1's two frame cells, `Λ_R`'s core without `NestedFirst` and
  without B2's closing (`cyclicShiftLambdaRCore₄RestPre`), B2's two frame cells inverted, the P-side (`cyclicShiftMiddlePSide`: `Λ_L`'s core without B5's
  closing, B5's units inverted, `blockStrandHexToHalf`, `blockStrandHalfToWord`), and the second stage of `g'`;
* `middleM_eq₆ : cyclicShiftMiddleM₅ = cyclicShiftMiddleM₆` — PROVED;
* `middleM_eq_stage1 : cyclicShiftMiddleM = cyclicShiftMiddleM₆` — the six Stage-1 moves.

Stage 2 (§7.5.D'') cancels the second-stage re-closings against the hexagon openings inside the slides and the kits; Stage 3 is the strand-level comparison
with `cyclicShiftReduce₀ ≪≫ cyclicShiftReduce₅.symm`. Mirror (BB) / Θ-half (CR): the same move with B4/O₅Θ.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `X_M` after S1.4b = `Y_M`, the explicit middle of Stage 1: of `O₅`'s g'-opening only the second stage `Front' ◁ HalfRToWordR' ▷ Back'` remains. -/
def cyclicShiftMiddleM₆ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (whiskerRightIso (blockBraidHalfRBackTail R R' S S') (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄RestPre R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftGFrame₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftGFrame₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.4b: `blockBraidFramedIso'⁻¹ ; blockBraidFramedIso'` and `blockBraidFramedToHalfR'⁻¹ ; blockBraidFramedToHalfR'` cancel between the g'-closing and `O₅`'s g'-opening. -/
theorem middleM_eq₆ (R R' S S' : B) : cyclicShiftMiddleM₅ R R' S S' = cyclicShiftMiddleM₆ R R' S S' := by
  have hFT : (blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ (blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).hom ▷ blockBraidBack R' R S' S) = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
  unfold cyclicShiftMiddleM₅ cyclicShiftMiddleM₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, blockBraidOpenR]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₁ R R' S S').hom ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₂ R R' S S').hom ⊗≫ (cyclicShiftMiddlePSide R R' S S').hom ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ (((blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).inv ▷ blockBraidBack R' R S' S) ≫ ((blockBraidFramedIso R' R S' S).inv ≫ (blockBraidFramedIso R' R S' S).hom) ≫ (blockBraidFront R' R S' S ◁ (blockBraidFramedToHalfR R' R S' S).hom ▷ blockBraidBack R' R S' S)) ≫ (blockBraidFront R' R S' S ◁ (blockBraidHalfRToWordR R' R S' S).hom ▷ blockBraidBack R' R S' S)) ⊗≫ 𝟙 (cyclicShiftOpenWord₅ R R' S S') := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄RestPre R R' S S').hom ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₁ R R' S S').hom ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftGFrame₂ R R' S S').hom ⊗≫ (cyclicShiftMiddlePSide R R' S S').hom ▷ (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ⊗≫
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ◁ (blockBraidFront R' R S' S ◁ (blockBraidHalfRToWordR R' R S' S).hom ▷ blockBraidBack R' R S' S) ⊗≫ 𝟙 (cyclicShiftOpenWord₅ R R' S S') := by rw [Iso.inv_hom_id, Category.id_comp, hFT, Category.id_comp]
    _ = _ := by bicategory

/-- Stage 1 of the M-half: `X_M = Y_M` (`cyclicShiftMiddleM₆`). -/
theorem middleM_eq_stage1 (R R' S S' : B) : cyclicShiftMiddleM R R' S S' = cyclicShiftMiddleM₆ R R' S S' := by
  rw [middleM_eq₁, middleM_eq₂, middleM_eq₃, middleM_eq₄, middleM_eq₅, middleM_eq₆]

end BraidedMonoidalBicategory
end Cattrace
