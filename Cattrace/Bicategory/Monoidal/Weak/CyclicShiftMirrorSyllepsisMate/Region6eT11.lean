import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6eT10
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5b

/-!
# Region 6e₁₁ of the MIRROR mate identity (Θ side): `Θᵐ_L'³₂ = Θᵐ_L'³₃` — the slide L4 at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT11` (md5 b46b62ae; generator `gen_region6eT11_mirror.py`). `Θᵐ_L`'s L4 is the inverse slide
`braidNat (braid S' (R' ⊗ S)) (𝟙 R)` of the strand `R` (FIRST slot in the mirror) across the block letter `b_{S',Qᵐ}` (`Qᵐ = R' ⊗ S`). As in the mirror Region6e6z
(Mᵐ's slide_Zᵐ, with `(R, R', S, S') ↦ (S, S', R, R')`): the letter is `a•_{S',R',S} ⊙ hexRSrc S' R' S ⊙ a•_{R',S,S'}` up to two units
(`cyclicShiftMirrorThetaSlideQLetter S R' S'`), so the slide decomposes by N1ᵐ (`braidNat_conj_id_weak`), N2ᵐ twice (`braidNat_comp_id_weak`), N1ᵐ at the hexagon
`hexR S' R' S` (`braidNat_hexRSrc_id R S' S R'`) and the expansion across `hexRTgt S' R' S` (`braidNat_hexRTgt_id_expand R S' S R'`) into the five letter slides
`braidNat (assocInv S' R' S) (𝟙 R)`, `braidNat (braid S' R' ⊗ₘ 𝟙 S) (𝟙 R)`, `braidNat (assoc R' S' S) (𝟙 R)`, `braidNat (𝟙 R' ⊗ₘ braid S' S) (𝟙 R)`,
`braidNat (assocInv R' S S') (𝟙 R)` between tensorators and `hexR` whiskers (`cyclicShiftMirrorThetaSlideQHex R R' S S'`, `thetaSlideQMirror_eq_hex`: five pinned `rw` and `rfl`).

* `cyclicShiftMirrorThetaLStrand₃ R R' S S' : f'ᵐ ⊙ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R'` — `Θᵐ_L'³₂` (the mirror Region6eT10) with L4's
  `(braidNat (braid S' (R' ⊗ S)) (𝟙 R)).symm` replaced by `(cyclicShiftMirrorThetaSlideQHex R R' S S').symm` verbatim;
* `thetaLMirrorStrand_eq₃ : cyclicShiftMirrorThetaLStrand₂ = cyclicShiftMirrorThetaLStrand₃` (`rw [cyclicShiftMirrorThetaLStrand₃, ← thetaSlideQMirror_eq_hex]; rfl`).

Dictionary of this module: the mirror of 6e6z's dictionary at the Θ letters — `hexS S R' S' ↦ hexR S' R' S` (Src/Tgt accordingly), `(assocUnit S R' S').symm ↦
assocCounit S' R' S`, `assocCounit S' S R' ↦ (assocUnit R' S S').symm`, `assoc S R' S' ↦ assocInv S' R' S`, `assoc S' S R' ↦ assocInv R' S S'`, the slot exchange of the
slides, whiskers and tensorators (`braidNat (𝟙 R) g ↦ braidNat gᵐ (𝟙 R)`, `tlWhisk R ↔ trWhisk _ R`, `tensorLeftComp R ↔ tensorRightComp _ R`, `braid R X ↦ braid Xᵐ R`);
the five rewrites ↦ BB's slot twins at the same letters `(R, S', S, R')` (`braidNat_hexRSrc_id`/`braidNat_hexRTgt_id_expand` of the mirror Region6e5b, where the lower
chain uses CS's `braidNat_id_hexSSrc`/`braidNat_id_hexSTgt_expand`). The strand is BB's mirror Region6eT10 text with L4's cell replaced, as CR edits his. A transcription
otherwise; the `rfl`s transcribe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter `b_{S',Qᵐ}` is `a•_{S',R',S} ⊙ hexRSrc S' R' S ⊙ a•_{R',S,S'}` up to the two unit cells (the mirror of `cyclicShiftThetaSlideQLetter`). -/
def cyclicShiftMirrorThetaSlideQLetter (S R' S' : B) :
    assocInv S' R' S ≫ hexRSrc S' R' S ≫ assocInv R' S S' ≅ braid S' (R' ⊗ S) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit S' R' S) (braid S' (R' ⊗ S) ≫ assoc R' S S' ≫ assocInv R' S S') ≪⊗≫
    whiskerLeftIso (braid S' (R' ⊗ S)) ((assocUnit R' S S').symm) ≪⊗≫ Iso.refl _

/-- The slide of `R` (first slot) across `b_{S',Qᵐ}` at strand level: N1ᵐ along `cyclicShiftMirrorThetaSlideQLetter`, N2ᵐ twice, N1ᵐ at `hexR S' R' S`, the
expansion across `hexRTgt S' R' S` — the letter slides `braidNat (assocInv S' R' S) (𝟙 R)`, `braidNat (braid S' R' ⊗ₘ 𝟙 S) (𝟙 R)`, `braidNat (assoc R' S' S) (𝟙 R)`,
`braidNat (𝟙 R' ⊗ₘ braid S' S) (𝟙 R)`, `braidNat (assocInv R' S S') (𝟙 R)` between the tensorators and the `hexR` whiskers. -/
def cyclicShiftMirrorThetaSlideQHex (R R' S S' : B) :
    (braid S' (R' ⊗ S) ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≅ braid (S' ⊗ (R' ⊗ S)) R ≫ (𝟙 R ⊗ₘ braid S' (R' ⊗ S)) :=
  whiskerRightIso (trWhisk (cyclicShiftMirrorThetaSlideQLetter S R' S') R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
      (whiskerRightIso (tensorRightComp (assocInv S' R' S) (hexRSrc S' R' S ≫ assocInv R' S S') R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
        squarePaste (braidNat (assocInv S' R' S) (𝟙 R))
          (whiskerRightIso (tensorRightComp (hexRSrc S' R' S) (assocInv R' S S') R).symm (braid ((R' ⊗ S) ⊗ S') R) ≪≫
            squarePaste
              (whiskerRightIso (trWhisk (hexR S' R' S) R) (braid (R' ⊗ (S ⊗ S')) R) ≪≫
              (whiskerRightIso (tensorRightComp (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)) R).symm (braid (R' ⊗ (S ⊗ S')) R) ≪≫
                squarePaste (braidNat (braid S' R' ⊗ₘ 𝟙 S) (𝟙 R))
                  (whiskerRightIso (tensorRightComp (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S) R).symm (braid (R' ⊗ (S ⊗ S')) R) ≪≫
                    squarePaste (braidNat (assoc R' S' S) (𝟙 R)) (braidNat (𝟙 R' ⊗ₘ braid S' S) (𝟙 R)) ≪≫
                    whiskerLeftIso (braid ((R' ⊗ S') ⊗ S) R) (tensorLeftComp R (assoc R' S' S) (𝟙 R' ⊗ₘ braid S' S))) ≪≫
                whiskerLeftIso (braid ((S' ⊗ R') ⊗ S) R) (tensorLeftComp R (braid S' R' ⊗ₘ 𝟙 S) (assoc R' S' S ≫ (𝟙 R' ⊗ₘ braid S' S)))) ≪≫
              whiskerLeftIso (braid ((S' ⊗ R') ⊗ S) R) (tlWhisk R (hexR S' R' S)).symm)
              (braidNat (assocInv R' S S') (𝟙 R)) ≪≫
            whiskerLeftIso (braid ((S' ⊗ R') ⊗ S) R) (tensorLeftComp R (hexRSrc S' R' S) (assocInv R' S S'))) ≪≫
        whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R) (tensorLeftComp R (assocInv S' R' S) (hexRSrc S' R' S ≫ assocInv R' S S'))) ≪≫
      whiskerLeftIso (braid (S' ⊗ (R' ⊗ S)) R) (tlWhisk R (cyclicShiftMirrorThetaSlideQLetter S R' S'))

/-- L4's slide `braidNat (braid S' (R' ⊗ S)) (𝟙 R)` at strand level (N1ᵐ, N2ᵐ, N2ᵐ, N1ᵐ at `hexR`, the expansion — BB's slot twins of the mirror Regions 6e5a/6e5b). -/
theorem thetaSlideQMirror_eq_hex (R R' S S' : B) :
    braidNat (braid S' (R' ⊗ S)) (𝟙 R) = cyclicShiftMirrorThetaSlideQHex R R' S S' := by
  rw [braidNat_conj_id_weak R (cyclicShiftMirrorThetaSlideQLetter S R' S'), braidNat_comp_id_weak R (assocInv S' R' S) (hexRSrc S' R' S ≫ assocInv R' S S'),
    braidNat_comp_id_weak R (hexRSrc S' R' S) (assocInv R' S S'), braidNat_hexRSrc_id R S' S R', braidNat_hexRTgt_id_expand R S' S R']
  rfl

/-- `Θᵐ_L'³₃`: `Θᵐ_L'³₂` with L4's slide at strand level (`cyclicShiftMirrorThetaSlideQHex R R' S S'`). -/
def cyclicShiftMirrorThetaLStrand₃ (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ≫ cyclicShiftMirror S S' R R' ≅ cyclicShiftMirrorMid S S' R R' :=
  whiskerLeftIso (braid (R' ⊗ S) (S' ⊗ R))
        ((cyclicShiftMirrorFramedLast S S' R R' ≪≫
              whiskerLeftIso (assocInv (S' ⊗ R) R' S)
                (whiskerRightIso (strandBlockFramedToHex S' R R' S) (assocInv R R' (S ⊗ S')))) ≪⊗≫
            whiskerRightIso (assocCounit (S' ⊗ R) R' S)
              (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
            whiskerRightIso (assocUnit S' R (R' ⊗ S))
              (hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
            Iso.refl (assoc S' R (R' ⊗ S) ≫ assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫
                 assocInv R R' (S ⊗ S'))) ≪⊗≫
      -- L1ᵐ in node F's HalfR form (B3ᵐ), now whiskered by the opened `P'ᵐ`
    whiskerRightIso
      (whiskerRightIso (blockBraidFramedIso R' S S' R ≪≫
          whiskerLeftIso (blockBraidFront R' S S' R)
            (whiskerRightIso (blockBraidFramedToHalfR R' S S' R) (blockBraidBack R' S S' R)))
        (assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfRHead R' R S' S)
        (hexRTgt (R' ⊗ S) S' R ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ blockBraidBack R' S S' R ≫ assoc S' R (R' ⊗ S)) ≪⊗≫
      whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R) (blockBraidHalfRBackTail R' R S' S) ≪⊗≫
      Iso.refl (assocInv (R' ⊗ S) S' R ≫ hexRTgt (R' ⊗ S) S' R))
      (assocInv S' R (R' ⊗ S) ≫ hexRTgt S' R (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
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
    -- L4 at strand level
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (braid (R' ⊗ S) S' ⊗ₘ 𝟙 R))
      (whiskerRightIso (cyclicShiftMirrorThetaSlideQHex R R' S S').symm
        ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    -- L5
    whiskerLeftIso (assocInv (R' ⊗ S) S' R)
      (whiskerRightIso (cyclicShiftMirrorKillThetaL R R' S S')
        (braid ((R' ⊗ S) ⊗ S') R ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `Θᵐ_L'³₂ = Θᵐ_L'³₃` (L4 replaced by its strand-level normal form). -/
theorem thetaLMirrorStrand_eq₃ (R R' S S' : B) :
    cyclicShiftMirrorThetaLStrand₂ R R' S S' = cyclicShiftMirrorThetaLStrand₃ R R' S S' := by
  rw [cyclicShiftMirrorThetaLStrand₃, ← thetaSlideQMirror_eq_hex]
  rfl

end BraidedMonoidalBicategory
end Cattrace
