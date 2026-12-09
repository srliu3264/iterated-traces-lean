import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT8
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB1

/-!
# Region 6e₉ of the lower mate identity (Θ side): `Θ_R'³₁ = Θ_R'³₂` — `g'` in node F's HalfL form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.4, step 6e₉, statements confirmed by CS 05:3xZ; the units lemma taken from BB's landed module).
Θ_R'³'s R4 opens `g' = b_{W,V}` by `cyclicShiftHexR4 S S' R R'` (`W = R' ⊗ R`, `V = S' ⊗ S`); brick B4 (`Region6eB4`,
`cyclicShiftHexR4_eq_blockBraidFramedToHalfL`) says `cyclicShiftHexR4 ≪⊗≫ [four unit cells] = blockBraidFramedIso R' R S' S ≪≫ Front' ◁ blockBraidFramedToHalfL R' R S' S ▷ Back'`.
The four unit cells are not in Θ_R; solving B4 for `cyclicShiftHexR4` puts their inverses after node F's opening, where they stay in the word:

* `cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units : cyclicShiftHexR4 S S' R R' = F's opening ≪⊗≫ U₄⁻¹ ≪⊗≫ U₃⁻¹ ≪⊗≫ U₂⁻¹ ≪⊗≫ U₁⁻¹ ≪⊗≫ 𝟙`
  (B4 solved for the chain cell) is BB's generic lemma in `CyclicShiftMirrorSyllepsisMate/Region6eB1` (landed 05:40Z, the same statement CR had drafted
  for this module, with the four cells written as the inverses of B4's insertions) — CITED here, not restated (rule 5);
* `cyclicShiftThetaRStrand₂ R R' S S' : cyclicShift R R' S S' ⊙ g' ≅ cyclicShiftMid S S' R R'` — `Θ_R'³₁` (Region6eT8) with R4's cell replaced by that
  right-hand side verbatim (BB's text); `thetaRStrand_eq₂ : cyclicShiftThetaRStrand₁ = cyclicShiftThetaRStrand₂` (one `rw`).

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT9.lean`): atom map as in 6a–6e₂; B4 ↦ the mirror of CR's B1 (BB's finding: the
mirror exchanges B1 and B4), so the mirror's four cells are the inverted mates' frame cells; otherwise a transcription.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ_R'³₂`: `Θ_R'³₁` with R4's `cyclicShiftHexR4 S S' R R'` replaced by the right-hand side of
`cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units` verbatim — `g'` in node F's HalfL form at the end. -/
def cyclicShiftThetaRStrand₂ (R R' S S' : B) :
    cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ cyclicShiftMid S S' R R' :=
  whiskerRightIso
    (cyclicShiftFramedLast R R' S S' ≪≫
      whiskerLeftIso (assoc R S' (S ⊗ R'))
        (whiskerRightIso (blockStrandNestedFirst R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
      whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
          assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
        (assocCounit (R' ⊗ R) S' S) ≪⊗≫
      Iso.refl (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫ assocInv R R' (S' ⊗ S) ≫
        (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))))
    (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    -- R4 in node F's HalfL form (brick B4 solved for `cyclicShiftHexR4`), the four re-closed units staying in the word
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S) ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)))
      (
        (blockBraidFramedIso R' R S' S ≪≫
          whiskerLeftIso (blockBraidFront R' R S' S)
            (whiskerRightIso (blockBraidFramedToHalfL R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit S' (S ⊗ R') R) ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S)) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm (assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) (whiskerRightIso (assocCounit R' (R ⊗ S') S).symm ((𝟙 R' ⊗ₘ assoc R S' S) ≫ hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          (whiskerLeftIso (assoc R' R (S' ⊗ S)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm (hexSTgt R' R (S' ⊗ S) ≫ assoc (S' ⊗ S) R' R))).symm ≪⊗≫
          Iso.refl ((assoc R' R (S' ⊗ S) ≫ hexSTgt R' R (S' ⊗ S)) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R5: `R⁻¹`
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        assocInv R R' (S' ⊗ S))
      (whiskerRightIso (hexR R R' (S' ⊗ S)).symm
        (assocInv R' (S' ⊗ S) R ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (assocCounit R R' (S' ⊗ S))
        (braid R (R' ⊗ (S' ⊗ S)) ≫ assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫
          (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R') ≫
        braid R (R' ⊗ (S' ⊗ S)))
      (whiskerRightIso (assocUnit R' (S' ⊗ S) R).symm
        ((braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R6
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (braidNat (𝟙 R) (braid R' (S' ⊗ S))).symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (cyclicShiftKillThetaR R R' S S')
        (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaRStrand_eq₂ (R R' S S' : B) :
    cyclicShiftThetaRStrand₁ R R' S S' = cyclicShiftThetaRStrand₂ R R' S S' := by
  unfold cyclicShiftThetaRStrand₁ cyclicShiftThetaRStrand₂
  rw [cyclicShiftHexR4_eq_blockBraidFramedToHalfL_units]

end BraidedMonoidalBicategory
end Cattrace
