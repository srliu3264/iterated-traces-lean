import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB3

/-!
# Region 6e₇ of the lower mate identity (Θ side): `Θ_L'³ = Θ_L'³₁` — `f'` in node F's HalfL form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.4, step 6e₇). The Θ chain is a chain of
local moves on the two halves `Θ_L'³ = cyclicShiftThetaLStrand`, `Θ_R'³ = cyclicShiftThetaRStrand` of `Θ₃ = cyclicShiftThetaStrand` (Region6d/7a),
each half keeping its type. First move on `Θ_L'³`: its L1, the opening `varSrcFirst (assocUnit R S' (S ⊗ R')).symm (hexS R S' (S ⊗ R'))` of `f'`
into the hexagon `S_{R,S',Q}` (`Q = S ⊗ R'`), is replaced by node F's opening `blockBraidFramedIso R S' S R' ≪≫ Front ◁ blockBraidFramedToHalfL R S' S R' ▷ Back`
with the two unit-only frame cells of brick B3 (`Region6eB3`, `cyclicShiftThetaOpenF_eq_blockBraidFramedToHalfL`), verbatim.

* `cyclicShiftThetaLStrand₁ R R' S S' : f' ⊙ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R'` — Region6d's text with L1's cell replaced by B3's
  right-hand side (L1 is already the first cell, so nothing moves);
* `thetaLStrand_eq₁ : cyclicShiftThetaLStrand = cyclicShiftThetaLStrand₁` — one `rw` (the analogue of CS's 6e₂ right half).

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT7.lean`): atom map as in 6a–6e₂; the brick ↦ the mirror of B3, which by BB's
finding is the mirror of CR's B4 pattern at the exchanged letters (the mirror exchanges B1 ↔ B4 and likewise B3 ↔ B2 in shape); otherwise a transcription.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θ_L'³₁`: Region6d's `Θ_L'³` with L1's cell `varSrcFirst (assocUnit R S' (S ⊗ R')).symm (hexS R S' (S ⊗ R'))` replaced by node F's opening of `f'`
and B3's two frame cells (the right-hand side of `cyclicShiftThetaOpenF_eq_blockBraidFramedToHalfL R R' S S'`). -/
def cyclicShiftThetaLStrand₁ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- L1 in node F's HalfL form (brick B3)
    whiskerRightIso
      (whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
          whiskerLeftIso (blockBraidFront R S' S R')
            (whiskerRightIso (blockBraidFramedToHalfL R S' S R') (blockBraidBack R S' S R')))
        (assocInv (S ⊗ R') R S') ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
        (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S') ≪⊗≫
      whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
      Iso.refl (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')))
      (braid ((S ⊗ R') ⊗ R) S' ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
        assoc (S' ⊗ S) R' R) ≪⊗≫
    -- L2
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S' ≫
        (braid R (S ⊗ R') ⊗ₘ 𝟙 S'))
      (whiskerRightIso (varSrcFirst (assocUnit (S ⊗ R') R S').symm (hexS (S ⊗ R') R S'))
        ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ assocInv R (S ⊗ R') S')
      (whiskerRightIso (hexR R (S ⊗ R') S').symm
        (assocInv (S ⊗ R') S' R ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
          assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')))
      (whiskerRightIso (assocCounit R (S ⊗ R') S')
        (braid R ((S ⊗ R') ⊗ S') ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R ≫
          (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')) ≫ braid R ((S ⊗ R') ⊗ S'))
      (whiskerRightIso (assocUnit (S ⊗ R') S' R).symm
        ((braid (S ⊗ R') S' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ braid S' (S ⊗ R')))
      (whiskerRightIso (braidNat (𝟙 R) (braid (S ⊗ R') S')).symm
        ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L5
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (cyclicShiftKillThetaL R R' S S')
        (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `Θ_L'³ = Θ_L'³₁` (brick B3, one `rw`). -/
theorem thetaLStrand_eq₁ (R R' S S' : B) :
    cyclicShiftThetaLStrand R R' S S' = cyclicShiftThetaLStrand₁ R R' S S' := by
  unfold cyclicShiftThetaLStrand cyclicShiftThetaLStrand₁
  rw [cyclicShiftThetaOpenF_eq_blockBraidFramedToHalfL]

end BraidedMonoidalBicategory
end Cattrace
