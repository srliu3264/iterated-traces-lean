import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eT10
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5b

/-!
# Region 6e₁₁ of the lower mate identity (Θ side): `Θ_L'³₂ = Θ_L'³₃` — the slide L4 at strand level

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.4a, step 6e₁₁, frozen). Θ_L's L4 is the
inverse slide `braidNat (𝟙 R) (braid (S ⊗ R') S')` of the strand `R` across the block letter `b_{Q,S'}` (`Q = S ⊗ R'`). As in CS's Region6e6z
(M's slide_Z, with `(R, R', S, S') ↦ (S, S', R, R')`): the letter is `a_{S,R',S'} ⊙ hexSSrc S R' S' ⊙ a_{S',S,R'}` up to two units
(`cyclicShiftThetaSlideQLetter S R' S'`), so the slide decomposes by N1 (`braidNat_id_conj_weak`), N2 twice (`braidNat_id_comp_weak`), N1 at the hexagon
`hexS S R' S'` (`braidNat_id_hexSSrc R S' S R'`) and the expansion across `hexSTgt S R' S'` (`braidNat_id_hexSTgt_expand R S' S R'`) into the five
letter slides `braidNat (𝟙 R) (assoc S R' S')`, `braidNat (𝟙 R) (𝟙 S ⊗ₘ braid R' S')`, `braidNat (𝟙 R) (assocInv S S' R')`,
`braidNat (𝟙 R) (braid S S' ⊗ₘ 𝟙 R')`, `braidNat (𝟙 R) (assoc S' S R')` between tensorators and `hexS` whiskers (`cyclicShiftThetaSlideQHex R R' S S'`,
`thetaSlideQ_eq_hex`: five pinned `rw` and `rfl`).

* `cyclicShiftThetaLStrand₃ R R' S S' : f' ⊙ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R'` — `Θ_L'³₂` (Region6eT10) with L4's
  `(braidNat (𝟙 R) (braid (S ⊗ R') S')).symm` replaced by `(cyclicShiftThetaSlideQHex R R' S S').symm` verbatim;
* `thetaLStrand_eq₃ : cyclicShiftThetaLStrand₂ = cyclicShiftThetaLStrand₃` (`rw [cyclicShiftThetaLStrand₃, ← thetaSlideQ_eq_hex]; rfl`).

Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eT11.lean`): the mirror of 6e6z's dictionary at the Θ letters — `hexS ↦ hexR`-type
letter, `braidNat_id_hexSSrc ↦ braidNat_id_hexRSrc` (Region6e5c, SU2), `tlWhisk ↔ trWhisk`; a transcription.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter `b_{Q,S'}` is `a_{S,R',S'} ⊙ hexSSrc S R' S' ⊙ a_{S',S,R'}` up to the two unit cells. -/
def cyclicShiftThetaSlideQLetter (S R' S' : B) :
    assoc S R' S' ≫ hexSSrc S R' S' ≫ assoc S' S R' ≅ braid (S ⊗ R') S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (assocUnit S R' S').symm (braid (S ⊗ R') S' ≫ assocInv S' S R' ≫ assoc S' S R') ≪⊗≫
    whiskerLeftIso (braid (S ⊗ R') S') (assocCounit S' S R') ≪⊗≫ Iso.refl _

/-- The slide of `R` across `b_{Q,S'}` at strand level: N1 along `cyclicShiftThetaSlideQLetter`, N2 twice, N1 at `hexS S R' S'`, the expansion across
`hexSTgt S R' S'` — the letter slides `braidNat (𝟙 R) (assoc S R' S')`, `braidNat (𝟙 R) (𝟙 S ⊗ₘ braid R' S')`, `braidNat (𝟙 R) (assocInv S S' R')`,
`braidNat (𝟙 R) (braid S S' ⊗ₘ 𝟙 R')`, `braidNat (𝟙 R) (assoc S' S R')` between the tensorators and the `hexS` whiskers. -/
def cyclicShiftThetaSlideQHex (R R' S S' : B) :
    (𝟙 R ⊗ₘ braid (S ⊗ R') S') ≫ braid R (S' ⊗ (S ⊗ R')) ≅ braid R ((S ⊗ R') ⊗ S') ≫ (braid (S ⊗ R') S' ⊗ₘ 𝟙 R) :=
  whiskerRightIso (tlWhisk R (cyclicShiftThetaSlideQLetter S R' S')).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
      (whiskerRightIso (tensorLeftComp R (assoc S R' S') (hexSSrc S R' S' ≫ assoc S' S R')).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
        squarePaste (braidNat (𝟙 R) (assoc S R' S'))
          (whiskerRightIso (tensorLeftComp R (hexSSrc S R' S') (assoc S' S R')).symm (braid R (S' ⊗ (S ⊗ R'))) ≪≫
            squarePaste
              (whiskerRightIso (tlWhisk R (hexS S R' S')) (braid R ((S' ⊗ S) ⊗ R')) ≪≫
              (whiskerRightIso (tensorLeftComp R (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R'))).symm (braid R ((S' ⊗ S) ⊗ R')) ≪≫
                squarePaste (braidNat (𝟙 R) (𝟙 S ⊗ₘ braid R' S'))
                  (whiskerRightIso (tensorLeftComp R (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R')).symm (braid R ((S' ⊗ S) ⊗ R')) ≪≫
                    squarePaste (braidNat (𝟙 R) (assocInv S S' R')) (braidNat (𝟙 R) (braid S S' ⊗ₘ 𝟙 R')) ≪≫
                    whiskerLeftIso (braid R (S ⊗ (S' ⊗ R'))) (tensorRightComp (assocInv S S' R') (braid S S' ⊗ₘ 𝟙 R') R)) ≪≫
                whiskerLeftIso (braid R (S ⊗ (R' ⊗ S'))) (tensorRightComp (𝟙 S ⊗ₘ braid R' S') (assocInv S S' R' ≫ (braid S S' ⊗ₘ 𝟙 R')) R)) ≪≫
              whiskerLeftIso (braid R (S ⊗ (R' ⊗ S'))) (trWhisk (hexS S R' S') R).symm)
              (braidNat (𝟙 R) (assoc S' S R')) ≪≫
            whiskerLeftIso (braid R (S ⊗ (R' ⊗ S'))) (tensorRightComp (hexSSrc S R' S') (assoc S' S R') R)) ≪≫
        whiskerLeftIso (braid R ((S ⊗ R') ⊗ S')) (tensorRightComp (assoc S R' S') (hexSSrc S R' S' ≫ assoc S' S R') R)) ≪≫
      whiskerLeftIso (braid R ((S ⊗ R') ⊗ S')) (trWhisk (cyclicShiftThetaSlideQLetter S R' S') R)

/-- L4's slide `braidNat (𝟙 R) (braid (S ⊗ R') S')` at strand level (N1, N2, N2, N1 at `hexS`, the expansion). -/
theorem thetaSlideQ_eq_hex (R R' S S' : B) :
    braidNat (𝟙 R) (braid (S ⊗ R') S') = cyclicShiftThetaSlideQHex R R' S S' := by
  rw [braidNat_id_conj_weak R (cyclicShiftThetaSlideQLetter S R' S'), braidNat_id_comp_weak R (assoc S R' S') (hexSSrc S R' S' ≫ assoc S' S R'),
    braidNat_id_comp_weak R (hexSSrc S R' S') (assoc S' S R'), braidNat_id_hexSSrc R S' S R', braidNat_id_hexSTgt_expand R S' S R']
  rfl

/-- `Θ_L'³₃`: `Θ_L'³₂` with L4's slide at strand level (`cyclicShiftThetaSlideQHex R R' S S'`). -/
def cyclicShiftThetaLStrand₃ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShiftMid S S' R R' :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R'))
        ((cyclicShiftFramedLast S S' R R' ≪≫
            whiskerLeftIso (assoc S R' (R ⊗ S'))
              (whiskerRightIso (blockStrandFramedToHex S R' R S') (assoc (S' ⊗ S) R' R))) ≪⊗≫
          whiskerRightIso (assocUnit S R' (R ⊗ S')).symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          whiskerRightIso (assocCounit (S ⊗ R') R S').symm
            (hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
          Iso.refl (assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫
            assoc (S' ⊗ S) R' R)) ≪⊗≫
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
        (assoc (S ⊗ R') R S' ≫ hexSTgt (S ⊗ R') R S' ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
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
      (whiskerRightIso (cyclicShiftThetaSlideQHex R R' S S').symm
        ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    -- L5
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (cyclicShiftKillThetaL R R' S S')
        (braid R (S' ⊗ (S ⊗ R')) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `Θ_L'³₂ = Θ_L'³₃` (L4 replaced by its strand-level normal form). -/
theorem thetaLStrand_eq₃ (R R' S S' : B) :
    cyclicShiftThetaLStrand₂ R R' S S' = cyclicShiftThetaLStrand₃ R R' S S' := by
  rw [cyclicShiftThetaLStrand₃, ← thetaSlideQ_eq_hex]
  rfl

end BraidedMonoidalBicategory
end Cattrace
