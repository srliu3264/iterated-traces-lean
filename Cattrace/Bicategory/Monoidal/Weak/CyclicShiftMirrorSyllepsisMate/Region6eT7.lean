import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eB3

/-!
# Region 6e₇ of the MIRROR mate identity (Θ side): `Θᵐ_L'³ = Θᵐ_L'³₁` — `f'ᵐ` in node F's HalfR form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT7` (md5 d8bfa462; generator `gen_region6eT7T8_mirror.py`). The mirror Θ chain is a
chain of local moves on the two halves `Θᵐ_L'³ = cyclicShiftMirrorThetaLStrand`, `Θᵐ_R'³ = cyclicShiftMirrorThetaRStrand` of `Θᵐ₃ = cyclicShiftMirrorThetaStrand`
(the mirror Regions 6d/7a), each half keeping its type. First move on `Θᵐ_L'³`: its L1, the opening `varSrcFirst (assocCounit (R' ⊗ S) S' R) (hexR (R' ⊗ S) S' R)`
of `f'ᵐ` into the hexagon `R_{Qᵐ,S',R}` (`Qᵐ = R' ⊗ S`), is replaced by node F's RIGHT-first opening
`blockBraidFramedIso R' S S' R ≪≫ Front ◁ blockBraidFramedToHalfR R' S S' R ▷ Back` with the two frame cells of brick B3ᵐ (the mirror `Region6eB3`,
`cyclicShiftMirrorThetaOpenF_eq_blockBraidFramedToHalfR`: CR's B1 pattern at `(R', R, S', S)`, with pentagon mates where the lower chain's B3 has units — BB's exchange).

* `cyclicShiftMirrorThetaLStrand₁ R R' S S' : f'ᵐ ⊙ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R'` — the mirror Region6d's text with L1's cell
  replaced by B3ᵐ's right-hand side (L1 is already the first cell, so nothing moves);
* `thetaLMirrorStrand_eq₁ : cyclicShiftMirrorThetaLStrand = cyclicShiftMirrorThetaLStrand₁` — one `rw` (the analogue of CS's 6e₂ right half).

Dictionary of this module: the text is BB's landed mirror Region6d (`cyclicShiftMirrorThetaLStrand`) edited as CR edits his: the one replaced cell is B3ᵐ's
right-hand side (F's HalfR form, `blockBraidFrontHalfRHead R' R S' S`, `blockBraidHalfRBackTail R' R S' S`), not the image of CR's B3 text (F's HalfL form,
units only). The `unfold` + `rw` proof transcribes.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Θᵐ_L'³₁`: the mirror Region6d's `Θᵐ_L'³` with L1's cell `varSrcFirst (assocCounit (R' ⊗ S) S' R) (hexR (R' ⊗ S) S' R)` replaced by node F's opening of
`f'ᵐ` and B3ᵐ's two frame cells (the right-hand side of `cyclicShiftMirrorThetaOpenF_eq_blockBraidFramedToHalfR R R' S S'`). -/
def cyclicShiftMirrorThetaLStrand₁ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    -- L1 in node F's HalfR form (brick B3ᵐ)
    whiskerRightIso
      (whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
          whiskerLeftIso (blockBraidFront R' S S' R)
            (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R)))
        (assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
        (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R))
      (braid S' (R ⊗ (R' ⊗ S)) ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
        assocInv R R' (S ⊗ S')) ≪⊗≫
    -- L2
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫
        (𝟙 S' ⊗ₘ braid (R' ⊗ S) R))
      (whiskerRightIso (varSrcFirst (assocCounit S' R (R' ⊗ S)) (hexR S' R (R' ⊗ S)))
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R)
      (whiskerRightIso (hexS S' (R' ⊗ S) R).symm
        (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
          assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocUnit S' (R' ⊗ S) R).symm
        (braid (S' ⊗ (R' ⊗ S)) R ≫ assocInv R S' (R' ⊗ S) ≫ assoc R S' (R' ⊗ S) ≫
          (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R) ≫ braid (S' ⊗ (R' ⊗ S)) R)
      (whiskerRightIso (assocCounit R S' (R' ⊗ S))
        ((𝟙 R ⊗ₘ braid S' (R' ⊗ S)) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (braidNat (braid S' (R' ⊗ S)) (𝟙 R)).symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_L'³ = Θᵐ_L'³₁` (brick B3ᵐ, one `rw`). -/
theorem thetaLMirrorStrand_eq₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaLStrand R R' S S' = cyclicShiftMirrorThetaLStrand₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaLStrand cyclicShiftMirrorThetaLStrand₁
  rw [cyclicShiftMirrorThetaOpenF_eq_blockBraidFramedToHalfR]

end BraidedMonoidalBicategory
end Cattrace
