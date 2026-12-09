import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2c

/-!
# Region 6f₂d: the M-half, Stage 1, move S1.3 — the first hexagon of `P'`'s two openings cancels

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D'). `O₀` opens `P'` by node G′'s
`blockStrandOpenNested S R' R S' = blockStrandNestedFirst ≪⊗≫ blockStrandNestedRest` (R1, then R2–R5 — `blockStrandOpenNested_eq_nestedFirst`, generic,
proved here); `Λ_R`'s core₄ starts with the same `blockStrandNestedFirst S R' R S'` (`lambdaRCore₄_split`, `rfl`). In `cyclicShiftMiddleHead₂` the inverse
first hexagon travels past the three f'-cells (`Front ◁ HalfRToWordR⁻¹ ▷ Back`, `blockBraidFrontHalfRHead`, `blockBraidHalfRBackTail`; disjoint factors)
and cancels: what remains of `O₀`'s `P'`-part is `blockStrandNestedRest⁻¹` (R2–R5 inverted, the second stage).

* `blockStrandNestedRest X Y Z W`, `blockStrandOpenNested_eq_nestedFirst` (generic bricks);
* `cyclicShiftLambdaRCore₄Rest`, `lambdaRCore₄_split`;
* `cyclicShiftMiddleHead₃ : Word₀ ≅ P ⊙ g'`, `middleM_head₃ : cyclicShiftMiddleHead₂ = cyclicShiftMiddleHead₃` — PROVED (three pinned interchanges,
  `inv_hom_whiskerRight`, coherence);
* `cyclicShiftMiddleM₃ := cyclicShiftMiddleHead₃ ≪≫ O₅`, `middleM_eq₃ : cyclicShiftMiddleM₂ = cyclicShiftMiddleM₃`.

Mirror (BB): the same on the Θ side with 5r-L2's `NestedFirst` at the Θ letters. Next (S1.4/S1.5): the tails against `O₅` (B2, B5).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- R2–R5 of `blockStrandOpenNested X Y Z W` (node G′): everything after the first hexagon `blockStrandNestedFirst`. -/
def blockStrandNestedRest (X Y Z W : B) :
    (𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ≫ assocInv X W (Y ⊗ Z) ≫ (braid X W ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ assocInv (W ⊗ X) Y Z ≅
      blockStrandWord X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ≫ assocInv X W (Y ⊗ Z))
      (whiskerRightIso (tensorIdRight (braid X W) Y Z).symm (assocInv (W ⊗ X) Y Z) ≪≫
        assocInvNat (braid X W) (𝟙 Y) (𝟙 Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W))
      (whiskerRightIso (pentRev X W Y Z).symm ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ X (hexS Y Z W))
      (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z))
      (whiskerRightIso (assocInvNat (𝟙 X) (braid Y W) (𝟙 Z))
        ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z))) ≪⊗≫
    Iso.refl _

/-- `blockStrandOpenNested` is its first hexagon followed by the rest. -/
theorem blockStrandOpenNested_eq_nestedFirst (X Y Z W : B) :
    blockStrandOpenNested X Y Z W = blockStrandNestedFirst X Y Z W ≪⊗≫ blockStrandNestedRest X Y Z W := by
  ext
  simp only [blockStrandOpenNested, blockStrandNestedFirst, blockStrandNestedRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Λ_R`'s core₄ after its first cell `blockStrandNestedFirst S R' R S'`. -/
def cyclicShiftLambdaRCore₄Rest (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≫ braid (R' ⊗ R) (S' ⊗ S) :=
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (syllepsisHexRStrandsW S' S R' R).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid S R))) (whiskerRightIso (tensorLeftIso₃₃ S' (hexS R' R S)).symm ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR S R' R)).symm (((𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) ((𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ assocInv R' R S) ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R' R S).symm) ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≫ assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ braid S (R' ⊗ R))) (whiskerRightIso (assocCounit S' (R' ⊗ R) S).symm ((𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ assocInv S S' (R' ⊗ R))
      (whiskerRightIso (hexR S S' (R' ⊗ R)).symm
        (assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S'))
      (whiskerRightIso (assocCounit S S' (R' ⊗ R))
        (braid S (S' ⊗ (R' ⊗ R)) ≫ assoc S' (R' ⊗ R) S ≫ assocInv S' (R' ⊗ R) S ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫
          assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S')) ≫ braid S (S' ⊗ (R' ⊗ R)))
      (whiskerRightIso (assocUnit S' (R' ⊗ R) S).symm (assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ braid (R' ⊗ R) S) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftSlideWStrand₂ R R' S S'

/-- `Λ_R`'s core₄ is `NestedFirst` followed by `cyclicShiftLambdaRCore₄Rest` (by `rfl`: the rest is a syntactic suffix). -/
theorem lambdaRCore₄_split (R R' S S' : B) :
    cyclicShiftLambdaRCore₄ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (blockStrandNestedFirst S R' R S') (assoc (S' ⊗ S) R' R) ≪⊗≫ cyclicShiftLambdaRCore₄Rest R R' S S' := rfl

/-- The head after S1.3: `P'` re-closed only through `blockStrandNestedRest⁻¹` (the hexagon `NestedFirst` cancelled against core₄'s). -/
def cyclicShiftMiddleHead₃ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidHalfRToWordR R S' S R').symm (blockBraidBack R S' S R'))) (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso (blockBraidFrontHalfRHead R R' S S') ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (whiskerRightIso (blockBraidHalfRBackTail R R' S S') (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄Rest R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₃ R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.3: `blockStrandNestedFirst⁻¹` (from `blockStrandOpenNested⁻¹`) commuted past the three f'-cells (disjoint factors) and cancelled against core₄'s `blockStrandNestedFirst`. -/
theorem middleM_head₃ (R R' S S' : B) : cyclicShiftMiddleHead₂ R R' S S' = cyclicShiftMiddleHead₃ R R' S S' := by
  unfold cyclicShiftMiddleHead₂ cyclicShiftMiddleHead₃
  rw [blockStrandOpenNested_eq_nestedFirst, lambdaRCore₄_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ≫ (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        ((blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≫ (blockBraidFront R S' S R' ≫ blockBraidHalfR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R))) ⊗≫
        (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by rw [whisker_exchange (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R))]
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFront R S' S R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ◁ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        ((blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≫ assocInv (R ⊗ S') S R' ◁ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R))) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by rw [whisker_exchange (blockBraidFrontHalfRHead R R' S S').hom ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R))]
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R) ≫ (blockBraidHalfRBackTail R R' S S').hom ▷ (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by bicategory
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ≫ 𝟙 (S ⊗ (R' ⊗ (R ⊗ S'))) ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by rw [whisker_exchange (blockBraidHalfRBackTail R R' S S').hom ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R)]
    _ = 𝟙 (cyclicShiftOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ◁ (assoc S R' (R ⊗ S') ◁ ((blockStrandNestedRest S R' R S').inv ▷ assoc (S' ⊗ S) R' R)) ⊗≫
        (blockBraidFront R S' S R' ◁ (blockBraidHalfRToWordR R S' S R').inv ▷ blockBraidBack R S' S R') ▷ (assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (blockBraidFrontHalfRHead R R' S S').hom ▷ ((hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R) ⊗≫ (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockBraidHalfRBackTail R R' S S').hom ▷ (((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ braid (R' ⊗ R) S') ≫ assocInv S S' (R' ⊗ R) ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R) ≫ assoc (S' ⊗ S) R' R)) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ ((blockStrandNestedFirst S R' R S').inv ▷ assoc (S' ⊗ S) R' R ≫ (blockStrandNestedFirst S R' R S').hom ▷ assoc (S' ⊗ S) R' R) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (cyclicShiftLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftLambdaLCore₃ R R' S S').hom ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫ 𝟙 (cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S)) := by bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory

/-- `X_M` after S1.3. -/
def cyclicShiftMiddleM₃ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  cyclicShiftMiddleHead₃ R R' S S' ≪≫ cyclicShiftOpen₅ R R' S S'

/-- `X_M² = X_M³`. -/
theorem middleM_eq₃ (R R' S S' : B) : cyclicShiftMiddleM₂ R R' S S' = cyclicShiftMiddleM₃ R R' S S' := by
  unfold cyclicShiftMiddleM₂ cyclicShiftMiddleM₃
  rw [middleM_head₃]

end BraidedMonoidalBicategory
end Cattrace
