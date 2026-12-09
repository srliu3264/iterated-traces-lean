import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f2c

/-!
# Region 6f₂d of the MIRROR mate identity: the Mᵐ-half, Stage 1, move S1.3ᵐ — the first hexagon of `P'ᵐ`'s two openings cancels

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f2d` (md5 e564ea4e; generator `gen_region6f2d_mirror.py`). `O₀ᵐ` opens `P'ᵐ` by node G's
`strandBlockOpenNested S' R R' S = strandBlockNestedFirst ≪⊗≫ strandBlockNestedRest` (R1, then R2–R5 — `strandBlockOpenNested_eq_nestedFirst`, generic, proved here);
`Λᵐ_R`'s core₄ starts with the same `strandBlockNestedFirst S' R R' S` (`lambdaRMirrorCore₄_split`, `rfl`). In `cyclicShiftMirrorMiddleHead₂` the inverse first hexagon
travels past the f'ᵐ-cells (`Front ◁ HalfLToWordL⁻¹ ▷ Back`, then the packaged `cyclicShiftMirrorHalfLToHex`; disjoint factors) and cancels: what remains of `O₀ᵐ`'s
`P'ᵐ`-part is `strandBlockNestedRest⁻¹` (R2–R5 inverted, the second stage).

* `strandBlockNestedRest X Y Z W`, `strandBlockOpenNested_eq_nestedFirst` (generic bricks, the G twins of CS's `blockStrandNestedRest`, `blockStrandOpenNested_eq_nestedFirst`);
* `cyclicShiftMirrorLambdaRCore₄Rest`, `lambdaRMirrorCore₄_split`;
* `cyclicShiftMirrorMiddleHead₃ : Word₀ᵐ ≅ Pᵐ ⊙ g'ᵐ`, `middleMMirror_head₃ : cyclicShiftMirrorMiddleHead₂ = cyclicShiftMirrorMiddleHead₃` — PROVED (TWO pinned interchanges
  where CS has three: the packaged B1ᵐ cell of the mirror Region6f2c stands for his Head and Tail; `inv_hom_whiskerRight`, coherence);
* `cyclicShiftMirrorMiddleM₃ := cyclicShiftMirrorMiddleHead₃ ≪≫ O₅ᵐ`, `middleMMirror_eq₃ : cyclicShiftMirrorMiddleM₂ = cyclicShiftMirrorMiddleM₃`.

Dictionary of this module: G′ `blockStrandNestedRest/OpenNested/Word S R' R S' ↦` G `strandBlockNestedRest/OpenNested/Word S' R R' S` (letters reversed; the cells
R2–R5 of node G in place of G′'s), the Region-6a–6c and F/G atoms at `(R, R', S, S')`; not a transcription: the calc has two interchanges, not three (the package).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- R2–R5 of `strandBlockOpenNested X Y Z W` (node G): everything after the first hexagon `strandBlockNestedFirst`. -/
def strandBlockNestedRest (X Y Z W : B) :
    (assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W ≫ (𝟙 (Y ⊗ Z) ⊗ₘ braid X W) ≫ assoc Y Z (W ⊗ X) ≅
      strandBlockWord X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W)
      (whiskerRightIso (tensorIdLeft Y Z (braid X W)).symm (assoc Y Z (W ⊗ X)) ≪≫
        assocNat (𝟙 Y) (𝟙 Z) (braid X W)) ≪⊗≫
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W))
      (whiskerRightIso (pentagonator Y Z X W).symm (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexR X Y Z) W)
      (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W))
      (whiskerRightIso (assocNat (𝟙 Y) (braid X Z) (𝟙 W))
        ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ≪⊗≫
    Iso.refl _

/-- `strandBlockOpenNested` is its first hexagon followed by the rest. -/
theorem strandBlockOpenNested_eq_nestedFirst (X Y Z W : B) :
    strandBlockOpenNested X Y Z W = strandBlockNestedFirst X Y Z W ≪⊗≫ strandBlockNestedRest X Y Z W := by
  ext
  simp only [strandBlockOpenNested, strandBlockNestedFirst, strandBlockNestedRest, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Λᵐ_R`'s core₄ after its first cell `strandBlockNestedFirst S' R R' S`. -/
def cyclicShiftMirrorLambdaRCore₄Rest (R R' S S' : B) :
    ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅ (braid ((S' ⊗ R) ⊗ R') S ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ braid (S ⊗ S') (R ⊗ R') :=
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S').symm (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (syllepsisHexSStrandsWR R R' S S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexR S R R') S').symm ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₃₃ (hexS R R' S) S').symm (((assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') ((braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit R R' S).symm S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≫ assocInv (R ⊗ R') S S' ≫ (braid (R ⊗ R') S ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit S (R ⊗ R') S') ((braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ assoc (R ⊗ R') S' S)
      (whiskerRightIso (hexS (R ⊗ R') S' S).symm
        (assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S))
      (whiskerRightIso (assocUnit (R ⊗ R') S' S).symm
        (braid ((R ⊗ R') ⊗ S') S ≫ assocInv S (R ⊗ R') S' ≫ assoc S (R ⊗ R') S' ≫ assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫
          assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S)) ≫ braid ((R ⊗ R') ⊗ S') S)
      (whiskerRightIso (assocCounit S (R ⊗ R') S') (assocInv S (R ⊗ R') S' ≫ (braid S (R ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorSlideWStrand₂ R R' S S'

/-- `Λᵐ_R`'s core₄ is `NestedFirst` followed by `cyclicShiftMirrorLambdaRCore₄Rest` (by `rfl`: the rest is a syntactic suffix). -/
theorem lambdaRMirrorCore₄_split (R R' S S' : B) :
    cyclicShiftMirrorLambdaRCore₄ R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (strandBlockNestedFirst S' R R' S) (assocInv R R' (S ⊗ S')) ≪⊗≫ cyclicShiftMirrorLambdaRCore₄Rest R R' S S' := rfl

/-- The head after S1.3ᵐ: `P'ᵐ` re-closed only through `strandBlockNestedRest⁻¹` (the hexagon `NestedFirst` cancelled against core₄'s). -/
def cyclicShiftMirrorMiddleHead₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R)
      (whiskerLeftIso (assocInv (S' ⊗ R) R' S) (whiskerRightIso (strandBlockNestedRest S' R R' S).symm (assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R' S S' R) (whiskerRightIso (blockBraidHalfLToWordL R' S S' R).symm (blockBraidBack R' S S' R)))
      (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorHalfLToHex R R' S S') (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) (cyclicShiftMirrorLambdaRCore₄Rest R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorLambdaLCore₃ R R' S S') (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- S1.3ᵐ: `strandBlockNestedFirst⁻¹` (from `strandBlockOpenNested⁻¹`) commuted past the two f'ᵐ-cells (disjoint factors) and cancelled against core₄'s `strandBlockNestedFirst`. -/
theorem middleMMirror_head₃ (R R' S S' : B) : cyclicShiftMirrorMiddleHead₂ R R' S S' = cyclicShiftMirrorMiddleHead₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddleHead₂ cyclicShiftMirrorMiddleHead₃
  rw [strandBlockOpenNested_eq_nestedFirst, lambdaRMirrorCore₄_split]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        ((blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ≫ (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S'))) ⊗≫
        (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ ((strandBlockNestedFirst S' R R' S).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        ((blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≫ (blockBraidFront R' S S' R ≫ blockBraidHalfL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S')))) ⊗≫
        (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ ((strandBlockNestedFirst S' R R' S).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by rw [whisker_exchange (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S')))]
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (((blockBraidFront R' S S' R ≫ blockBraidHalfL R' S S' R ≫ blockBraidBack R' S S' R) ≫ assocInv (S' ⊗ R) R' S) ◁ ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S')) ≫ (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (strandBlockFramed S' R R' S ≫ assocInv R R' (S ⊗ S'))) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ ((strandBlockNestedFirst S' R R' S).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by bicategory
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫
        ((cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ ((strandBlockNestedFirst S' R R' S).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by rw [whisker_exchange (cyclicShiftMirrorHalfLToHex R R' S S').hom ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))]
    _ = 𝟙 (cyclicShiftMirrorOpenWord₀ R R' S S') ⊗≫ (blockBraidFront R' S S' R ≫ blockBraidWordL R' S S' R ≫ blockBraidBack R' S S' R) ◁ (assocInv (S' ⊗ R) R' S ◁ ((strandBlockNestedRest S' R R' S).inv ▷ assocInv R R' (S ⊗ S'))) ⊗≫
        (blockBraidFront R' S S' R ◁ (blockBraidHalfLToWordL R' S S' R).inv ▷ blockBraidBack R' S S' R) ▷ (assocInv (S' ⊗ R) R' S ≫ ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫
        (cyclicShiftMirrorHalfLToHex R R' S S').hom ▷ (((assoc S' R R' ⊗ₘ 𝟙 S) ≫ (braid S' (R ⊗ R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≫ assocInv R R' (S ⊗ S')) ⊗≫ (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ ((strandBlockNestedFirst S' R R' S).inv ▷ assocInv R R' (S ⊗ S') ≫ (strandBlockNestedFirst S' R R' S).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ hexSTgt R' S (S' ⊗ R)) ◁ (cyclicShiftMirrorLambdaRCore₄Rest R R' S S').hom ⊗≫ (cyclicShiftMirrorLambdaLCore₃ R R' S S').hom ▷ braid (S ⊗ S') (R ⊗ R') ⊗≫ 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) := by bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory

/-- `Xᵐ_M` after S1.3. -/
def cyclicShiftMirrorMiddleM₃ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  cyclicShiftMirrorMiddleHead₃ R R' S S' ≪≫ cyclicShiftMirrorOpen₅ R R' S S'

/-- `Xᵐ_M² = Xᵐ_M³`. -/
theorem middleMMirror_eq₃ (R R' S S' : B) : cyclicShiftMirrorMiddleM₂ R R' S S' = cyclicShiftMirrorMiddleM₃ R R' S S' := by
  unfold cyclicShiftMirrorMiddleM₂ cyclicShiftMirrorMiddleM₃
  rw [middleMMirror_head₃]

end BraidedMonoidalBicategory
end Cattrace
