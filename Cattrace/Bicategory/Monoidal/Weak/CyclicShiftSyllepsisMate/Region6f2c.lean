import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1

/-!
# Region 6f₂c: the M-half, Stage 1, move S1.2 — the f'-openings cancel

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). In `cyclicShiftMiddleHead₁` the f'-re-closing
`(blockBraidFramedIso ≪≫ Front ◁ blockBraidOpenR ▷ Back)⁻¹` (from `O₀⁻¹`) is followed by `cyclicShiftOpenF`, which by brick B1 is
`blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfR ▷ Back` whiskered, then the two frame cells `blockBraidFrontHalfRHead`, `blockBraidHalfRBackTail`.
Since `blockBraidOpenR = blockBraidFramedToHalfR ≪≫ blockBraidHalfRToWordR`, the `FramedIso` pair and the `FramedToHalfR` pair cancel; what remains of
`O₀`'s f'-part is the second stage inverted, `Front ◁ blockBraidHalfRToWordR⁻¹ ▷ Back`.

* `cyclicShiftMiddleHead₂ : Word₀ ≅ P ⊙ g'` — the head after S1.2;
* `middleM_head₂ : cyclicShiftMiddleHead₁ = cyclicShiftMiddleHead₂` — PROVED (`rw [B1]`, two cancellations `inv_hom_whiskerRight`, coherence);
* `cyclicShiftMiddleM₂ := cyclicShiftMiddleHead₂ ≪≫ O₅`, `middleM_eq₂ : cyclicShiftMiddleM₁ = cyclicShiftMiddleM₂`.

Mirror (BB): the same with B3's form (`cyclicShiftThetaOpenF_eq_blockBraidFramedToHalfL`) on the Θ side / the mirror bricks.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The head after S1.2: of O₀'s f'-part only the second stage inverted (`Front ◁ HalfRToWordR⁻¹ ▷ Back`) remains, then B1's two frame cells. -/
def cyclicShiftMiddleHead₂ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandOpenNested S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (whiskerRightIso (blockBraidHalfRBackTail R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₃ R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.2: `cyclicShiftOpenF` in B1's form; `blockBraidFramedIso⁻¹ ; blockBraidFramedIso` and `blockBraidFramedToHalfR⁻¹ ; blockBraidFramedToHalfR` cancel. -/
theorem middleM_head₂ (R R' S S' : B) : cyclicShiftMiddleHead₁ R R' S S' = cyclicShiftMiddleHead₂ R R' S S' := by
  have hFI : ((blockBraidFramedIso R S' S R').inv ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (blockBraidFramedIso R S' S R').hom ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) = 𝟙 _ := inv_hom_whiskerRight _ _
  have hFT : (blockBraidFront R S' S R' ◁ (blockBraidFramedToHalfR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (blockBraidFront R S' S R' ◁ (blockBraidFramedToHalfR R S' S R').hom ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) = 𝟙 _ := by
    rw [← comp_whiskerRight, ← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id, id_whiskerRight]
  unfold cyclicShiftMiddleHead₁ cyclicShiftMiddleHead₂
  rw [cyclicShiftOpenF_eq_blockBraidFramedToHalfR]
  ext
  simp only [blockBraidOpenR, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ (blockStrandOpenNested S R' R S').inv ▷ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFront R S' S R' ◁ (blockBraidFramedToHalfR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ ((blockBraidFramedIso R S' S R').inv ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (blockBraidFramedIso R S' S R').hom ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ≫ (blockBraidFront R S' S R' ◁ (blockBraidFramedToHalfR R S' S R').hom ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFrontHalfRHead R R' S S').hom ▷ (hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄ R R' S S').hom ⊗≫
        (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ (blockStrandOpenNested S R' R S').inv ▷ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        𝟙 ((blockBraidFront R S' S R' ≫ blockBraidHalfR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (blockBraidFrontHalfRHead R R' S S').hom ▷ (hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄ R R' S S').hom ⊗≫
        (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by rw [hFI, Category.id_comp, hFT]
    _ = _ := by bicategory


/-- `X_M` after S1.2. -/
def cyclicShiftMiddleM₂ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  cyclicShiftMiddleHead₂ R R' S S' ≪≫ cyclicShiftOpen₅ R R' S S'

/-- `X_M¹ = X_M²`. -/
theorem middleM_eq₂ (R R' S S' : B) : cyclicShiftMiddleM₁ R R' S S' = cyclicShiftMiddleM₂ R R' S S' := by
  unfold cyclicShiftMiddleM₁ cyclicShiftMiddleM₂
  rw [middleM_head₂]

end BraidedMonoidalBicategory
end Cattrace
