import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT9
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5c

/-!
# Region 6e₁₂ of the lower mate identity (Θ side): `Θ_R'³₂ = Θ_R'³₃` — the slide R6 at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's DESIGN57.md §7.4.4a, step 6e₁₂; the Θ-side
analogue of CS's Region6e6z). In `Θ_R'³₂` (CR's Region6eT9) the cell R6 is the slide `(braidNat (𝟙 R) (braid R' (S' ⊗ S))).symm` of the
strand `R` across the letter `b_{R',V}`, `V = S' ⊗ S` — a STRAND past a BLOCK, so the R-hexagon `hexR R' S' S`
(`hexRSrc R' S' S = a_{R',S',S} ⊙ b_{R',V} ⊙ a_{S',S,R'}`): the letter is `a•_{R',S',S} ⊙ hexRSrc R' S' S ⊙ a•_{S',S,R'}` up to the unit cells
`ε_{R',S',S}`, `η⁻¹_{S',S,R'}`. Five rewrites at the Iso level, no coherence proof:

* `cyclicShiftThetaSlideVLetter R' S S' : a•_{R',S',S} ≫ hexRSrc R' S' S ≫ a•_{S',S,R'} ≅ braid R' (S' ⊗ S)`;
* `cyclicShiftThetaSlideVHex` — the slide at strand level: N1 along the letter iso (`braidNat_id_conj_weak`), N2 twice (`braidNat_id_comp_weak`,
  pinned), N1 at `hexR R' S' S` (`braidNat_id_hexRSrc R R' S' S`, Region6e5c), the expansion across `hexRTgt R' S' S`
  (`braidNat_id_hexRTgt_expand R R' S' S`); the remaining atoms are the letter slides `braidNat (𝟙 R) (assocInv R' S' S)`,
  `braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)`, `braidNat (𝟙 R) (assoc S' R' S)`, `braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)`, `braidNat (𝟙 R) (assocInv S' S R')`,
  the tensorators, `tlWhisk R (hexR R' S' S)`/`trWhisk`, `tlWhisk R μ`/`trWhisk μ R`;
* `thetaSlideV_eq_hex` — the five `rw`, then `rfl`;
* `cyclicShiftThetaRStrand₃` := `Θ_R'³₂`'s text with `(braidNat (𝟙 R) (braid R' (S' ⊗ S))).symm` replaced by `(cyclicShiftThetaSlideVHex R R' S S').symm`
  (R7, the kill `cyclicShiftKillThetaR`, and R8, `braidNat (𝟙 R) (assocInv S' S R')`, stay atoms); `thetaRStrand_eq₃ : cyclicShiftThetaRStrand₂ = cyclicShiftThetaRStrand₃`.

The single-strand slides inside (`braidNat (𝟙 R) (braid R' S')`, `braidNat (𝟙 R) (braid R' S)`) are exposed by `braidNat_tensor_snd_right (braid R' S') S R`
and `braidNat_tensor_snd_left (braid R' S) S' R` (BraidingNaturalityTensorFactor) when 6f needs them — not here.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT12.lean`).** As for Region6e6z: atom map of the Θ chain, `hexRSrc/hexRTgt/hexR R' S' S ↦
hexSSrc/hexSTgt/hexS` at the mirror letters, `assocUnit ↔ assocCounit`, `assoc ↔ assocInv`; the five rewrites use the first-slot twins (`braidNat g (𝟙 Z)`
forms of N1/N2 and of Region6e5c at `hexS`); the `rfl`s transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter `b_{R',V}` is `a•_{R',S',S} ⊙ hexRSrc R' S' S ⊙ a•_{S',S,R'}` up to the two unit cells `ε_{R',S',S}`, `η⁻¹_{S',S,R'}`. -/
def cyclicShiftThetaSlideVLetter (R' S S' : B) :
    assocInv R' S' S ≫ hexRSrc R' S' S ≫ assocInv S' S R' ≅ braid R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit R' S' S) (braid R' (S' ⊗ S) ≫ assoc S' S R' ≫ assocInv S' S R') ≪⊗≫
    whiskerLeftIso (braid R' (S' ⊗ S)) (assocUnit S' S R').symm ≪⊗≫ Iso.refl _

/-- The slide of `R` across `b_{R',V}` at strand level: N1 along `cyclicShiftThetaSlideVLetter`, N2 twice, N1 at `hexR R' S' S`, the expansion
across `hexRTgt R' S' S` — the letter slides `braidNat (𝟙 R) (assocInv R' S' S)`, `braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S)`, `braidNat (𝟙 R) (assoc S' R' S)`,
`braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)`, `braidNat (𝟙 R) (assocInv S' S R')` between the tensorators and the `hexR` whiskers. -/
def cyclicShiftThetaSlideVHex (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid R' (S' ⊗ S)) ≫ braid R ((S' ⊗ S) ⊗ R') ≅ braid R (R' ⊗ (S' ⊗ S)) ≫ (braid R' (S' ⊗ S) ⊗ₘ 𝟙 R) :=
  whiskerRightIso (tlWhisk R (cyclicShiftThetaSlideVLetter R' S S')).symm (braid R ((S' ⊗ S) ⊗ R')) ≪≫
      (whiskerRightIso (tensorLeftComp R (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R')).symm (braid R ((S' ⊗ S) ⊗ R')) ≪≫
        squarePaste (braidNat (𝟙 R) (assocInv R' S' S))
          (whiskerRightIso (tensorLeftComp R (hexRSrc R' S' S) (assocInv S' S R')).symm (braid R ((S' ⊗ S) ⊗ R')) ≪≫
            squarePaste
              (whiskerRightIso (tlWhisk R (hexR R' S' S)) (braid R (S' ⊗ (S ⊗ R'))) ≪≫
              (whiskerRightIso (tensorLeftComp R (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S))).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
                squarePaste (braidNat (𝟙 R) (braid R' S' ⊗ₘ 𝟙 S))
                  (whiskerRightIso (tensorLeftComp R (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S)).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
                    squarePaste (braidNat (𝟙 R) (assoc S' R' S)) (braidNat (𝟙 R) (𝟙 S' ⊗ₘ braid R' S)) ≪≫
                    whiskerLeftIso (braid R ((S' ⊗ R') ⊗ S)) (tensorRightComp (assoc S' R' S) (𝟙 S' ⊗ₘ braid R' S) R)) ≪≫
                whiskerLeftIso (braid R ((R' ⊗ S') ⊗ S)) (tensorRightComp (braid R' S' ⊗ₘ 𝟙 S) (assoc S' R' S ≫ (𝟙 S' ⊗ₘ braid R' S)) R)) ≪≫
              whiskerLeftIso (braid R ((R' ⊗ S') ⊗ S)) (trWhisk (hexR R' S' S) R).symm)
              (braidNat (𝟙 R) (assocInv S' S R')) ≪≫
            whiskerLeftIso (braid R ((R' ⊗ S') ⊗ S)) (tensorRightComp (hexRSrc R' S' S) (assocInv S' S R') R)) ≪≫
        whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (tensorRightComp (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R') R)) ≪≫
      whiskerLeftIso (braid R (R' ⊗ (S' ⊗ S))) (trWhisk (cyclicShiftThetaSlideVLetter R' S S') R)

/-- R6 at strand level (N1, N2, N2, N1 at `hexR`, the expansion). -/
theorem thetaSlideV_eq_hex (R R' S S' : B) :
    braidNat (𝟙 R) (braid R' (S' ⊗ S)) = cyclicShiftThetaSlideVHex R R' S S' := by
  rw [braidNat_id_conj_weak R (cyclicShiftThetaSlideVLetter R' S S'),
    braidNat_id_comp_weak R (assocInv R' S' S) (hexRSrc R' S' S ≫ assocInv S' S R'),
    braidNat_id_comp_weak R (hexRSrc R' S' S) (assocInv S' S R'), braidNat_id_hexRSrc R R' S' S, braidNat_id_hexRTgt_expand R R' S' S]
  rfl

/-- `Θ_R'³₃`: `Θ_R'³₂` (Region6eT9) with R6 at strand level (`cyclicShiftThetaSlideVHex`); R7, R8 unchanged. -/
def cyclicShiftThetaRStrand₃ (R R' S S' : B) :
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
    -- R6 at strand level
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ braid (S' ⊗ S) R'))
      (whiskerRightIso (cyclicShiftThetaSlideVHex R R' S S').symm (assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R7
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (cyclicShiftKillThetaR R R' S S')
        (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- R8
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (braidNat (𝟙 R) (assocInv S' S R')) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `Θ_R'³₂ = Θ_R'³₃` (`thetaSlideV_eq_hex`). -/
theorem thetaRStrand_eq₃ (R R' S S' : B) :
    cyclicShiftThetaRStrand₂ R R' S S' = cyclicShiftThetaRStrand₃ R R' S S' := by
  rw [cyclicShiftThetaRStrand₃, ← thetaSlideV_eq_hex]
  rfl

end BraidedMonoidalBicategory
end Cattrace
