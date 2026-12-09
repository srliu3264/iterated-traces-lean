import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a1M2

/-!
# Region 6f₅a₁: the four-slide block of the P′-side in strand form

Part module of Region6f5a (`pPrime_eq_nf`, the normal form of the P′-side of `M₁₆`; `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD
block; G1 hand RB, 2026-12-02; plan: the four strand identities instead of a flat chain with boundary bricks, CS2's and the lead's word of
2026-12-02). `cyclicShiftSlideWHexMid R R' S S'` slides the strand `S` across `S ⊗ a_{S',R',R}` and the three letters of `S ⊗ hexSTgt R' R S'`, the block
crossing of `S` closed before and after each slide. By the four slide identities (`strandSlideAssoc_eq`, `strandSlideWhiskerRight_eq`,
`strandSlideAssocInv_eq`, `strandSlideWhiskerLeft_eq`: BrickStrandSlideA, R, Ai, L) each letter slide is its strand cell between the opening
of the block before it and the closing after it; the closing after one slide and the opening before the next are the same cell inverted and
cancel, so the block is the opening `strandBlockOpenR S S' R' R`, the four strand cells in the cyclic order A, R, A′, L with the two
unfusions after the first, and the closing `(strandBlockOpenR S R' R S')⁻¹`.

* `cyclicShiftSlideWHexMidStrand R R' S S'`: the strand form, eight cells, with the type of `cyclicShiftSlideWHexMid R R' S S'`. Its Yang–Baxter
  cells and far moves are those of the two crossing slides: `tensorRightIso₆₆ (breenFramedIsoMirror S R' S').symm R` and
  `braidInterchange R' S S' R` (`strandSlideWhiskerRight S R' S' R`), `(braidInterchange S R R' S').symm` and
  `tensorLeftIso₆₆ R' (breenFramedIsoMirror S R S').symm` (`strandSlideWhiskerLeft S R' R S'`) — the forms the HEAD block's B0 consumes.
* `slideWHexMid_eq_strand`: `cyclicShiftSlideWHexMid R R' S S' = cyclicShiftSlideWHexMidStrand R R' S S'` — the four identities substituted
  into the strand form, then the cancellations of Region6f5a1M1–M2 and coherence.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The four-slide block of the P′-side in strand form: the opening `strandBlockOpenR S S' R' R` of the block crossing `b_{S,S'⊗(R'⊗R)}`, the
strand cells of `S` across `a_{S',R',R}`, `b_{R',S'} ⊗ R`, `a•_{R',S',R}`, `R' ⊗ b_{R,S'}` (the two unfusions of `S ⊗ hexSTgt R' R S'` after the
first), the closing `(strandBlockOpenR S R' R S')⁻¹` into `b_{S,R'⊗(R⊗S')}`. -/
def cyclicShiftSlideWHexMidStrand (R R' S S' : B) :
    ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ≫ braid S (S' ⊗ (R' ⊗ R)) ≅
      braid S (R' ⊗ (R ⊗ S')) ≫ ((((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S)) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (strandBlockOpenR S S' R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ hexSTgt R' R S')) (strandSlideAssoc S S' R' R) ≪⊗≫
    whiskerRightIso ((tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (strandSlideWhiskerRight S R' S' R) ((assoc S' R' R ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (strandSlideAssocInv S R' S' R) (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (strandSlideWhiskerLeft S R' R S') ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerRightIso ((strandBlockOpenR S R' R S').symm) (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- **The four-slide block is its strand form.** -/
theorem slideWHexMid_eq_strand (R R' S S' : B) : cyclicShiftSlideWHexMid R R' S S' = cyclicShiftSlideWHexMidStrand R R' S S' := by
  unfold cyclicShiftSlideWHexMidStrand
  rw [strandSlideAssoc_eq, strandSlideWhiskerRight_eq, strandSlideAssocInv_eq, strandSlideWhiskerLeft_eq]
  unfold cyclicShiftSlideWHexMid
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ (braid S ((S' ⊗ R') ⊗ R) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ (braid S ((S' ⊗ R') ⊗ R) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ braid S (S' ⊗ (R' ⊗ R))) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ◁ ((strandBlockOpenR S S' R' R).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S') ≫ (𝟙 S ⊗ₘ assoc S' R' R)) ◁ ((strandBlockOpenR S S' R' R).inv) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((braidNat (𝟙 S) (assoc S' R' R)).hom) ⊗≫
        ((𝟙 S ⊗ₘ hexSTgt R' R S')) ◁ ((strandBlockOpenL S S' R' R).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (tensorLeftComp S (𝟙 R' ⊗ₘ braid R S') (assocInv R' S' R ≫ (braid R' S' ⊗ₘ 𝟙 R))).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((tensorLeftComp S (assocInv R' S' R) (braid R' S' ⊗ₘ 𝟙 R)).inv ▷ (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid S R') ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ (𝟙 (S' ⊗ R') ⊗ₘ braid S R) ≫ assocInv (S' ⊗ R') R S ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ◁ ((strandBlockOpenL S S' R' R).inv ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((braidNat (𝟙 S) (braid R' S' ⊗ₘ 𝟙 R)).hom ▷ ((assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) ◁ ((strandBlockOpenL S R' S' R).inv ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((braidNat (𝟙 S) (assocInv R' S' R)).hom ▷ (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ◁ ((strandBlockOpenR S R' S' R).inv ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫
        (braidNat (𝟙 S) (𝟙 R' ⊗ₘ braid R S')).hom ▷ ((assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').hom ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        (strandBlockOpenR S R' R S').inv ▷ (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S)) ⊗≫
        𝟙 (braid S (R' ⊗ (R ⊗ S')) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S))) ⊗≫ 𝟙 _ := by
          rw [← (slideWHexMid_strand_moves₁ R R' S S').trans ((slideWHexMid_strand_moves₂ R R' S S'))]
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
