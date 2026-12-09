import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a1

/-!
# Region 6f₅a₃T: the tail of the slide block of the P′-side in strand form

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD
block; G1 hand RB2, 2026-12-02). The strand form `cyclicShiftSlideWHexMidStrand R R' S S'` of the four-slide block (Region6f5a1) is eight
cells. The normal form of the `P'`-side changes the first two (the opening `strandBlockOpenR S S' R' R` cancels against the path's closing; the
type-A slide `strandSlideAssoc S S' R' R` takes the un-kill of `S×R` in); the other six are carried along unchanged. They are named here, so
that the proofs about the first two see them as one cell:

* `cyclicShiftSlideWHexMidStrandTail R R' S S'`: the two unfusions of `S ⊗ hexSTgt R' R S'`, `strandSlideWhiskerRight S R' S' R`,
  `strandSlideAssocInv S R' S' R`, `strandSlideWhiskerLeft S R' R S'`, the closing `(strandBlockOpenR S R' R S')⁻¹` — from
  `(S ⊗ hexSTgt R' R S') ⊙ L(S; S', R', R)` to `b_{S,R'⊗(R⊗S')} ⊙ ((R' ⊗ b_{R,S'}) ⊗ S) ⊙ (a•_{R',S',R} ⊗ S) ⊙ ((b_{R',S'} ⊗ R) ⊗ S)`;
* `slideWHexMidStrand_eq_tail`: the strand form is the opening, the type-A slide and the tail (definitions and coherence).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of the strand form of the four-slide block: its last six cells (the two unfusions, the strand cells of `b_{R',S'} ⊗ R`,
`a•_{R',S',R}`, `R' ⊗ b_{R,S'}`, the closing `(strandBlockOpenR S R' R S')⁻¹`). -/
def cyclicShiftSlideWHexMidStrandTail (R R' S S' : B) :
    (𝟙 S ⊗ₘ hexSTgt R' R S') ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≅
      braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (strandSlideWhiskerRight S R' S' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (strandSlideAssocInv S R' S' R) (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (strandSlideWhiskerLeft S R' R S') ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerRightIso ((strandBlockOpenR S R' R S').symm) (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- The strand form of the four-slide block is the opening `strandBlockOpenR S S' R' R`, the type-A slide `strandSlideAssoc S S' R' R` and the
tail. -/
theorem slideWHexMidStrand_eq_tail (R R' S S' : B) :
    cyclicShiftSlideWHexMidStrand R R' S S' =
      (Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (strandBlockOpenR S S' R' R) ≪⊗≫
        whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S')) (strandSlideAssoc S S' R' R) ≪⊗≫
        whiskerRightIso (cyclicShiftSlideWHexMidStrandTail R R' S S') ((assoc S' R' R ⊗ₘ 𝟙 S)) ≪⊗≫
        Iso.refl _) := by
  unfold cyclicShiftSlideWHexMidStrand cyclicShiftSlideWHexMidStrandTail
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
