import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT9
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5c

/-!
# Region 6e₁₂ of the MIRROR mate identity (Θ side): `Θᵐ_R'³₂ = Θᵐ_R'³₃` — the slide S6 at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT12` (md5 0e864e2a; generator `gen_region6eT12_mirror.py`; the Θ-side analogue of the
mirror Region6e6z). In `Θᵐ_R'³₂` (the mirror Region6eT9) the cell S6 is the slide `(braidNat (braid (S ⊗ S') R') (𝟙 R)).symm` of the strand `R` (FIRST slot in
the mirror) across the letter `b_{Vᵐ,R'}`, `Vᵐ = S ⊗ S'` — a block past a strand, so the S-hexagon `hexS S S' R'`
(`hexSSrc S S' R' = a•_{S,S',R'} ⊙ b_{Vᵐ,R'} ⊙ a•_{R',S,S'}`): the letter is `a_{S,S',R'} ⊙ hexSSrc S S' R' ⊙ a_{R',S,S'}` up to the unit cells
`η⁻¹_{S,S',R'}`, `ε_{R',S,S'}`. Five rewrites at the Iso level, no coherence proof — with BB's slot twins:

* `cyclicShiftMirrorThetaSlideVLetter R' S S' : a_{S,S',R'} ≫ hexSSrc S S' R' ≫ a_{R',S,S'} ≅ braid (S ⊗ S') R'`;
* `cyclicShiftMirrorThetaSlideVHex` — the slide at strand level: N1ᵐ along the letter iso (`braidNat_conj_id_weak`), N2ᵐ twice (`braidNat_comp_id_weak`,
  pinned), N1ᵐ at `hexS S S' R'` (`braidNat_hexSSrc_id R R' S' S`, the mirror Region6e5c), the expansion across `hexSTgt S S' R'`
  (`braidNat_hexSTgt_id_expand R R' S' S`); the remaining atoms are the letter slides `braidNat (assoc S S' R') (𝟙 R)`, `braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)`,
  `braidNat (assocInv S R' S') (𝟙 R)`, `braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)`, `braidNat (assoc R' S S') (𝟙 R)`, the tensorators, `trWhisk (hexS S S' R') R`/`tlWhisk`,
  `trWhisk μ R`/`tlWhisk R μ`;
* `thetaSlideVMirror_eq_hex` — the five `rw`, then `rfl`;
* `cyclicShiftMirrorThetaRStrand₃` := `Θᵐ_R'³₂`'s text with `(braidNat (braid (S ⊗ S') R') (𝟙 R)).symm` replaced by `(cyclicShiftMirrorThetaSlideVHex R R' S S').symm`
  (S7, the kill `cyclicShiftMirrorKillThetaR`, and S8, `braidNat (assoc R' S S') (𝟙 R)`, stay atoms); `thetaRMirrorStrand_eq₃ : cyclicShiftMirrorThetaRStrand₂ = cyclicShiftMirrorThetaRStrand₃`.

The single-strand slides inside (`braidNat (braid S' R') (𝟙 R)`, `braidNat (braid S R') (𝟙 R)`) are exposed by the library's `braidNat_tensor_fst_left/right`
(BraidingNaturalityTensorFactor) when the mirror of 6f needs them — not here.

Dictionary of this module: as for the mirror Region6e6z at the Θ letters — `hexR R' S' S ↦ hexS S S' R'` (Src/Tgt accordingly), `assocCounit R' S' S ↦
(assocUnit S S' R').symm`, `(assocUnit S' S R').symm ↦ assocCounit R' S S'`, `assocInv R' S' S ↦ assoc S S' R'`, `assocInv S' S R' ↦ assoc R' S S'`, the slot exchange of
the slides, whiskers and tensorators (`braidNat (𝟙 R) g ↦ braidNat gᵐ (𝟙 R)`, `tlWhisk R ↔ trWhisk _ R`, `tensorLeftComp R ↔ tensorRightComp _ R`, `braid R X ↦ braid Xᵐ R`);
the five rewrites ↦ the slot twins at the same letters `(R, R', S', S)`. The strand is BB's mirror Region6eT9 text with S6's cell replaced, as SU2 edits CR's;
whiskering sides and composition order unchanged; the `rfl`s transcribe. Not a transcription: nothing beyond the slot exchange.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter `b_{Vᵐ,R'}` is `a_{S,S',R'} ⊙ hexSSrc S S' R' ⊙ a_{R',S,S'}` up to the two unit cells `η⁻¹_{S,S',R'}`, `ε_{R',S,S'}`
(the mirror of `cyclicShiftThetaSlideVLetter`). -/
def cyclicShiftMirrorThetaSlideVLetter (R' S S' : B) :
    assoc S S' R' ≫ hexSSrc S S' R' ≫ assoc R' S S' ≅ braid (S ⊗ S') R' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocUnit S S' R').symm) (braid (S ⊗ S') R' ≫ assocInv R' S S' ≫ assoc R' S S') ≪⊗≫
    whiskerLeftIso (braid (S ⊗ S') R') (assocCounit R' S S') ≪⊗≫ Iso.refl _

/-- The slide of `R` (first slot) across `b_{Vᵐ,R'}` at strand level: N1ᵐ along `cyclicShiftMirrorThetaSlideVLetter`, N2ᵐ twice, N1ᵐ at `hexS S S' R'`, the
expansion across `hexSTgt S S' R'` — the letter slides `braidNat (assoc S S' R') (𝟙 R)`, `braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R)`, `braidNat (assocInv S R' S') (𝟙 R)`,
`braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)`, `braidNat (assoc R' S S') (𝟙 R)` between the tensorators and the `hexS` whiskers. -/
def cyclicShiftMirrorThetaSlideVHex (R R' S S' : B) :
    (braid (S ⊗ S') R' ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R ≅ braid ((S ⊗ S') ⊗ R') R ≫ (𝟙 R ⊗ₘ braid (S ⊗ S') R') :=
  whiskerRightIso (trWhisk (cyclicShiftMirrorThetaSlideVLetter R' S S') R).symm (braid (R' ⊗ (S ⊗ S')) R) ≪≫
      (whiskerRightIso (tensorRightComp (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S') R).symm (braid (R' ⊗ (S ⊗ S')) R) ≪≫
        squarePaste (braidNat (assoc S S' R') (𝟙 R))
          (whiskerRightIso (tensorRightComp (hexSSrc S S' R') (assoc R' S S') R).symm (braid (R' ⊗ (S ⊗ S')) R) ≪≫
            squarePaste
              (whiskerRightIso (trWhisk (hexS S S' R') R) (braid ((R' ⊗ S) ⊗ S') R) ≪≫
              (whiskerRightIso (tensorRightComp (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')) R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
                squarePaste (braidNat (𝟙 S ⊗ₘ braid S' R') (𝟙 R))
                  (whiskerRightIso (tensorRightComp (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S') R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
                    squarePaste (braidNat (assocInv S R' S') (𝟙 R)) (braidNat (braid S R' ⊗ₘ 𝟙 S') (𝟙 R)) ≪≫
                    whiskerLeftIso (braid (S ⊗ (R' ⊗ S')) R) (tensorLeftComp R (assocInv S R' S') (braid S R' ⊗ₘ 𝟙 S'))) ≪≫
                whiskerLeftIso (braid (S ⊗ (S' ⊗ R')) R) (tensorLeftComp R (𝟙 S ⊗ₘ braid S' R') (assocInv S R' S' ≫ (braid S R' ⊗ₘ 𝟙 S')))) ≪≫
              whiskerLeftIso (braid (S ⊗ (S' ⊗ R')) R) (tlWhisk R (hexS S S' R')).symm)
              (braidNat (assoc R' S S') (𝟙 R)) ≪≫
            whiskerLeftIso (braid (S ⊗ (S' ⊗ R')) R) (tensorLeftComp R (hexSSrc S S' R') (assoc R' S S'))) ≪≫
        whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (tensorLeftComp R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S'))) ≪≫
      whiskerLeftIso (braid ((S ⊗ S') ⊗ R') R) (tlWhisk R (cyclicShiftMirrorThetaSlideVLetter R' S S'))

/-- S6 at strand level (N1ᵐ, N2ᵐ, N2ᵐ, N1ᵐ at `hexS`, the expansion — BB's slot twins of the mirror Regions 6e5a/6e5c). -/
theorem thetaSlideVMirror_eq_hex (R R' S S' : B) :
    braidNat (braid (S ⊗ S') R') (𝟙 R) = cyclicShiftMirrorThetaSlideVHex R R' S S' := by
  rw [braidNat_conj_id_weak R (cyclicShiftMirrorThetaSlideVLetter R' S S'),
    braidNat_comp_id_weak R (assoc S S' R') (hexSSrc S S' R' ≫ assoc R' S S'),
    braidNat_comp_id_weak R (hexSSrc S S' R') (assoc R' S S'), braidNat_hexSSrc_id R R' S' S, braidNat_hexSTgt_id_expand R R' S' S]
  rfl

/-- `Θᵐ_R'³₃`: `Θᵐ_R'³₂` (the mirror Region6eT9) with S6 at strand level (`cyclicShiftMirrorThetaSlideVHex`); S7, S8 unchanged. -/
def cyclicShiftMirrorThetaRStrand₃ (R R' S S' : B) :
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
    -- S6 at strand level
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (braid R' (S ⊗ S') ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaSlideVHex R R' S S').symm (assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S7
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorKillThetaR R R' S S')
        (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- S8
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_R'³₂ = Θᵐ_R'³₃` (`thetaSlideVMirror_eq_hex`). -/
theorem thetaRMirrorStrand_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaRStrand₂ R R' S S' = cyclicShiftMirrorThetaRStrand₃ R R' S S' := by
  rw [cyclicShiftMirrorThetaRStrand₃, ← thetaSlideVMirror_eq_hex]
  rfl

end BraidedMonoidalBicategory
end Cattrace
