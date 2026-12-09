import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4a

/-!
# Region 6f₅a₂: the P′-side of `M₁₆` on its own letters — `cyclicShiftPPrimeCore`, `pPrime_eq_core`

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD
block; G1 hand RB2, 2026-12-02). The first factor of `middleM₁₆_split` (Region6f4a) is `Iso.refl _ ≪⊗≫ F₀ ≪⊗≫ Y₁ ≪⊗≫ Y₂ ≪⊗≫ GBF : Word₀ ≅ v3`
(Region6f3h, Region6f3g2). Its four blocks are whiskered on the left by the letters of the f'-block and `a_{S,R',R⊗S'}`, which no cell of the
`P'`-side touches. This module takes them out:

* `cyclicShiftPPrimeCore R R' S S'`: the four cells on the `P'`-letters alone — `cyclicShiftPBFrame`, `cyclicShiftRCoreSuffixA`,
  `cyclicShiftPPartLeft`, `cyclicShiftGBFrame` — from `blockStrandWord S R' R S' ⊙ a_{S'⊗S,R',R}` to
  `b_{S,R'⊗(R⊗S')} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{R'⊗R,S',S} ⊙ (the opened g'-block)`;
* `pPrime_eq_core`: the `P'`-side is the core whiskered by the f'-letters (coherence; the four cells are atoms).

The normal form is then computed on the core (Region6f5a3M1–M2, Region6f5a).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The `P'`-side of `M₁₆` on the `P'`-letters: brick PB's frame, `A` (the un-kill with the closing of `S' ⊗ hexRTgt S R' R`), `cyclicShiftPPartLeft`
(the merge and the four letter slides of `S`), brick GB's frame. -/
def cyclicShiftPPrimeCore (R R' S S' : B) :
    blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≅
      braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftPBFrame R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (cyclicShiftRCoreSuffixA R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftPPartLeft R R' S S') (((𝟙 S' ⊗ₘ assoc R' R S) ≫ ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso (braid S (R' ⊗ (R ⊗ S'))) (cyclicShiftGBFrame R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The `P'`-side of `M₁₆` (the first factor of `middleM₁₆_split`) is its core whiskered by the letters of the f'-block and `a_{S,R',R⊗S'}`. -/
theorem pPrime_eq_core (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ cyclicShiftStage3F₀ R R' S S' ≪⊗≫ cyclicShiftStage3Y₁ R R' S S' ≪⊗≫ cyclicShiftStage3Y₂ R R' S S' ≪⊗≫
        cyclicShiftStage3GBF R R' S S' : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftV3 R R' S S') =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S'))
          (cyclicShiftPPrimeCore R R' S S') ≪⊗≫
        Iso.refl _ := by
  unfold cyclicShiftStage3F₀ cyclicShiftStage3Y₁ cyclicShiftStage3Y₂ cyclicShiftStage3GBF cyclicShiftPPrimeCore
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
