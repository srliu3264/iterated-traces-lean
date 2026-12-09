import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT8
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB4

/-!
# Region 6e₉ of the MIRROR mate identity (Θ side): `Θᵐ_R'³₁ = Θᵐ_R'³₂` — `g'ᵐ` in node F's HalfR form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT9` (md5 1afc8ddb; generator `gen_region6eT9_mirror.py`). `Θᵐ_R'³`'s S4 opens
`g'ᵐ = b_{Vᵐ,Wᵐ}` by `cyclicShiftMirrorHexR4 S S' R R'` (`Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`); brick B4ᵐ (the mirror `Region6eB4`,
`cyclicShiftMirrorHexR4_eq_blockBraidFramedToHalfR`) writes it as `varSrcLast η_{R,R',Vᵐ}` of node F's RIGHT-first opening
`blockBraidFramedIso S S' R R' ≪≫ Front ◁ blockBraidFramedToHalfR S S' R R' ▷ Back` followed by the two frame cells `blockBraidFrontHalfRHead S R' R S'`,
`blockBraidHalfRBackTail S R' R S'` (CR's B1 pattern at `(S, R', R, S')`, pentagon mates) — BB's exchange: where CR's T9 cites BB's generic UNITS lemma
(B4 solved for the chain cell, F's HalfL form), the mirror cites B4ᵐ, already in the form "chain cell = F's form", so nothing is solved for.

* `cyclicShiftMirrorThetaRStrand₂ R R' S S' : cyclicShiftMirror R R' S S' ⊙ g'ᵐ ≅ cyclicShiftMirrorMid S S' R R'` — `Θᵐ_R'³₁` (the mirror Region6eT8) with
  S4's cell replaced by B4ᵐ's right-hand side verbatim (its trailing `Iso.refl _` written out as Lean elaborates it);
* `thetaRMirrorStrand_eq₂ : cyclicShiftMirrorThetaRStrand₁ = cyclicShiftMirrorThetaRStrand₂` (one `rw`).

Dictionary of this module: the text is BB's mirror Region6eT8 edited as CR edits his; the one replaced cell is B4ᵐ's right-hand side (F's HalfR form with mates,
inside `varSrcLast (assocUnit R R' (S ⊗ S'))`), not the image of CR's units text (F's HalfL form, four re-closed units). The `unfold` + `rw` proof transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ_R'³₂`: `Θᵐ_R'³₁` with S4's `cyclicShiftMirrorHexR4 S S' R R'` replaced by the right-hand side of
`cyclicShiftMirrorHexR4_eq_blockBraidFramedToHalfR` verbatim — `g'ᵐ` in node F's HalfR form at the end. -/
def cyclicShiftMirrorThetaRStrand₂ (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R') ≅ cyclicShiftMirrorMid S S' R R' :=
  whiskerRightIso
    (cyclicShiftMirrorFramedLast R R' S S' ≪≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R)
        (whiskerRightIso (strandBlockNestedFirst R' S S' R) (assocInv S S' (R ⊗ R'))) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
          assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
        (assocUnit S S' (R ⊗ R')).symm ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫
        (𝟙 (S ⊗ S') ⊗ₘ braid R' R)))
    (braid (S ⊗ S') (R ⊗ R')) ≪⊗≫
    -- S4 in node F's HalfR form (brick B4ᵐ: the chain cell as `varSrcLast η_{R,R',Vᵐ}` of F's opening with the two mate frame cells)
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R))
      (varSrcLast (assocUnit R R' (S ⊗ S'))
        (whiskerRightIso (blockBraidFramedIso S S' R R' ≪≫
            whiskerLeftIso (blockBraidFront S S' R R')
              (whiskerRightIso (blockBraidFramedToHalfR S S' R R') (blockBraidBack S S' R R')))
          (assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerRightIso (blockBraidFrontHalfRHead S R' R S')
          (hexRTgt (S ⊗ S') R R' ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ blockBraidBack S S' R R' ≫ assoc R R' (S ⊗ S')) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ S') R R' ≫ hexRTgt (S ⊗ S') R R') (blockBraidHalfRBackTail S R' R S') ≪⊗≫
        Iso.refl (assocInv (S ⊗ S') R R' ≫ (braid (S ⊗ S') R ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R')))) ≪⊗≫
    -- S5: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        assoc (S ⊗ S') R' R)
      (whiskerRightIso (hexS (S ⊗ S') R' R).symm
        (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S5: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit (S ⊗ S') R' R).symm
        (braid ((S ⊗ S') ⊗ R') R ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫
          (𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R) ≫
        braid ((S ⊗ S') ⊗ R') R)
      (whiskerRightIso (assocCounit R (S ⊗ S') R')
        ((𝟙 R ⊗ₘ braid (S ⊗ S') R') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S6
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid (S ⊗ S') R') (𝟙 R)).symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S7
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorKillThetaR R R' S S')
        (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S8
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_R'³₁ = Θᵐ_R'³₂` (brick B4ᵐ, one `rw`). -/
theorem thetaRMirrorStrand_eq₂ (R R' S S' : B) :
    cyclicShiftMirrorThetaRStrand₁ R R' S S' = cyclicShiftMirrorThetaRStrand₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaRStrand₁ cyclicShiftMirrorThetaRStrand₂
  rw [cyclicShiftMirrorHexR4_eq_blockBraidFramedToHalfR]

end BraidedMonoidalBicategory
end Cattrace
