import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dc

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 7

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 5: cancel (assocUnit R' (S' ⊗ S) R).symm with step 50 (right, 1 runs)
* reduction step 6: cancel (whiskerLeftEquivUnit R' (assocUnit S' S R)).symm with step 57 (right, 1 runs)

Continued in Region6fT26de.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `HKSeg₃₂` with `HKD₅₃` replaced by `HKF₉`. -/
def cyclicShiftMirrorThetaHKD₉₄ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₁ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₂_eq_HKD₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₂ R R' S S' = cyclicShiftMirrorThetaHKD₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₂ cyclicShiftMirrorThetaHKD₉₄
  rw [thetaHKDMirror₅₃_eq_HKF₉_d]

/-- `HKSeg₃₃` with `HKSeg₃₂` replaced by `HKD₉₄`. -/
def cyclicShiftMirrorThetaHKD₉₅ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKD₉₄ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₃_eq_HKD₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₃ R R' S S' = cyclicShiftMirrorThetaHKD₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₃ cyclicShiftMirrorThetaHKD₉₅
  rw [thetaHKSegMirror₃₂_eq_HKD₉₄]

/-- `HKF₈` with `HKSeg₃₃` replaced by `HKD₉₅`. -/
def cyclicShiftMirrorThetaHKD₉₆ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S))) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₉₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈_eq_HKD₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈ R R' S S' = cyclicShiftMirrorThetaHKD₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈ cyclicShiftMirrorThetaHKD₉₆
  rw [thetaHKSegMirror₃₃_eq_HKD₉₅]

/-- `HKD₉₂` with `HKF₈` replaced by `HKD₉₆`. -/
def cyclicShiftMirrorThetaHKD₉₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKD₉₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₂_eq_HKD₉₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₂ R R' S S' = cyclicShiftMirrorThetaHKD₉₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₂ cyclicShiftMirrorThetaHKD₉₇
  rw [thetaHKFMirror₈_eq_HKD₉₆]

/-- `HKD₉₃` with `HKD₉₂` replaced by `HKD₉₇`. -/
def cyclicShiftMirrorThetaHKD₉₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₉₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₃_eq_HKD₉₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₃ R R' S S' = cyclicShiftMirrorThetaHKD₉₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₃ cyclicShiftMirrorThetaHKD₉₈
  rw [thetaHKDMirror₉₂_eq_HKD₉₇]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₅ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ((assocCounit R R' (S ⊗ S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) (assoc R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₅ (R R' S S' : B) :
    braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' (S' ⊗ S) R) (braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₃₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁_eq_HKL₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁ R R' S S' = cyclicShiftMirrorThetaHKL₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁ cyclicShiftMirrorThetaHKL₄₅ cyclicShiftMirrorThetaHKSeg₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁_eq_HKL₄₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁ R R' S S' = cyclicShiftMirrorThetaHKL₄₅ R R' S S' := by
  rw [thetaHKSegMirror₁_eq_HKL₄₅]

/-- `HKSeg₃₄` with `HKSeg₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₆ (R R' S S' : B) :
    braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₄₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₅₁ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₄_eq_HKL₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₄ R R' S S' = cyclicShiftMirrorThetaHKL₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₄ cyclicShiftMirrorThetaHKL₄₆
  rw [thetaHKSegMirror₁_eq_HKL₄₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₆ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₅ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₅₁ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₇ (R R' S S' : B) :
    braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' (S' ⊗ S) R) (braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₃₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₄₆_eq_HKL₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₄₆ R R' S S' = cyclicShiftMirrorThetaHKL₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₄₆ cyclicShiftMirrorThetaHKL₄₇ cyclicShiftMirrorThetaHKL₄₅ cyclicShiftMirrorThetaHKSeg₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₃₄_eq_HKL₄₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₄ R R' S S' = cyclicShiftMirrorThetaHKL₄₇ R R' S S' := by
  rw [thetaHKSegMirror₃₄_eq_HKL₄₆, thetaHKLMirror₄₆_eq_HKL₄₇]

/-- `HKF₉` with `HKSeg₃₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₈ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅x R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₄₇ R R' S S' ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉_eq_HKL₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉ R R' S S' = cyclicShiftMirrorThetaHKL₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉ cyclicShiftMirrorThetaHKL₄₈
  rw [thetaHKSegMirror₃₄_eq_HKL₄₇_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₅ (R R' S S' : B) := ((assocUnit R' (S' ⊗ S) R).symm) ≪≫ (assocUnit R' (S' ⊗ S) R)

theorem thetaHKPairCMirror₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₅ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀g (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPairC₅ R R' S S') (braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₃₆ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₄₈_eq_HKF₁₀g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₄₈ R R' S S' = cyclicShiftMirrorThetaHKF₁₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₄₈ cyclicShiftMirrorThetaHKF₁₀g cyclicShiftMirrorThetaHKPair₅x cyclicShiftMirrorThetaHKL₄₇ cyclicShiftMirrorThetaHKPairC₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 5. -/
def cyclicShiftMirrorThetaHKF₁₀ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerRightIso (Iso.refl (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R)) (braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₃₆ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀g_eq_HKF₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀g R R' S S' = cyclicShiftMirrorThetaHKF₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀g cyclicShiftMirrorThetaHKF₁₀
  rw [thetaHKPairCMirror₅_eq]

theorem thetaHKFMirror₉_eq_HKF₁₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉ R R' S S' = cyclicShiftMirrorThetaHKF₁₀ R R' S S' := by
  rw [thetaHKFMirror₉_eq_HKL₄₈, thetaHKLMirror₄₈_eq_HKF₁₀g, thetaHKFMirror₁₀g_eq_HKF₁₀]

/-- `HKD₉₄` with `HKF₉` replaced by `HKF₁₀`. -/
def cyclicShiftMirrorThetaHKD₉₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₁ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₁₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₄_eq_HKD₉₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₄ R R' S S' = cyclicShiftMirrorThetaHKD₉₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₄ cyclicShiftMirrorThetaHKD₉₉
  rw [thetaHKFMirror₉_eq_HKF₁₀_d]

/-- `HKD₉₅` with `HKD₉₄` replaced by `HKD₉₉`. -/
def cyclicShiftMirrorThetaHKD₁₀₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKD₉₉ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₅_eq_HKD₁₀₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₅ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₅ cyclicShiftMirrorThetaHKD₁₀₀
  rw [thetaHKDMirror₉₄_eq_HKD₉₉]

/-- `HKD₉₆` with `HKD₉₅` replaced by `HKD₁₀₀`. -/
def cyclicShiftMirrorThetaHKD₁₀₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S))) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₀₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₆_eq_HKD₁₀₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₆ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₆ cyclicShiftMirrorThetaHKD₁₀₁
  rw [thetaHKDMirror₉₅_eq_HKD₁₀₀]

/-- `HKD₉₇` with `HKD₉₆` replaced by `HKD₁₀₁`. -/
def cyclicShiftMirrorThetaHKD₁₀₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKD₁₀₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₇_eq_HKD₁₀₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₇ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₇ cyclicShiftMirrorThetaHKD₁₀₂
  rw [thetaHKDMirror₉₆_eq_HKD₁₀₁]

/-- `HKD₉₈` with `HKD₉₇` replaced by `HKD₁₀₂`. -/
def cyclicShiftMirrorThetaHKD₁₀₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₁₀₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₈_eq_HKD₁₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₈ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₈ cyclicShiftMirrorThetaHKD₁₀₃
  rw [thetaHKDMirror₉₇_eq_HKD₁₀₂]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₇ (R R' S S' : B) :
    assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S') (braid S R) ≪≫ whiskerLeftIso (assocInv R' S' (S ⊗ R)) (tensorIdLeft R' S' (braid S R))).symm) (assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso ((pentRev R' S' R S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (tensorRightIso₃₃ (hexS R' S' R) S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) (whiskerRightIso ((assocInvNat (𝟙 R') (braid S' R) (𝟙 S)).symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S' S R)).symm) (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (pentRev R' R S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S)) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid R' R) S' S).symm (assocInv (R ⊗ R') S' S) ≪≫ assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso ((pentRev R R' S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R R' S') S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (cyclicShiftMirrorThetaHKSeg₃₇ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S' S R)).symm) (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₃₁_eq_HKL₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₁ R R' S S' = cyclicShiftMirrorThetaHKL₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₁ cyclicShiftMirrorThetaHKL₄₉ cyclicShiftMirrorThetaHKSeg₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₃₁_eq_HKL₄₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₁ R R' S S' = cyclicShiftMirrorThetaHKL₄₉ R R' S S' := by
  rw [thetaHKSegMirror₃₁_eq_HKL₄₉]

/-- `HKD₉₉` with `HKSeg₃₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₀ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₄₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₁₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₉_eq_HKL₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₉ R R' S S' = cyclicShiftMirrorThetaHKL₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₉ cyclicShiftMirrorThetaHKL₅₀
  rw [thetaHKSegMirror₃₁_eq_HKL₄₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (tensorLeftIso₃₃ R' (hexS S' S R)) ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    cyclicShiftMirrorThetaHKN₁₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKD₅₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (cyclicShiftMirrorThetaHKSeg₉ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKDMirror₅₁_eq_HKL₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₅₁ R R' S S' = cyclicShiftMirrorThetaHKL₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₅₁ cyclicShiftMirrorThetaHKL₅₁ cyclicShiftMirrorThetaHKSeg₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₅₁_eq_HKL₅₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₅₁ R R' S S' = cyclicShiftMirrorThetaHKL₅₁ R R' S S' := by
  rw [thetaHKDMirror₅₁_eq_HKL₅₁]

/-- `HKSeg₃₆` with `HKD₅₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₂ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₅ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₅₁ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₆_eq_HKL₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₆ R R' S S' = cyclicShiftMirrorThetaHKL₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₆ cyclicShiftMirrorThetaHKL₅₂
  rw [thetaHKDMirror₅₁_eq_HKL₅₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₉ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₃ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₉ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₈ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₅₂_eq_HKL₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₅₂ R R' S S' = cyclicShiftMirrorThetaHKL₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₅₂ cyclicShiftMirrorThetaHKL₅₃ cyclicShiftMirrorThetaHKL₅₁ cyclicShiftMirrorThetaHKSeg₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₃₆_eq_HKL₅₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₆ R R' S S' = cyclicShiftMirrorThetaHKL₅₃ R R' S S' := by
  rw [thetaHKSegMirror₃₆_eq_HKL₅₂, thetaHKLMirror₅₂_eq_HKL₅₃]

/-- `HKF₁₀` with `HKSeg₃₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₄ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerRightIso (Iso.refl (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R)) (braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKL₅₃ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀_eq_HKL₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀ R R' S S' = cyclicShiftMirrorThetaHKL₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀ cyclicShiftMirrorThetaHKL₅₄
  rw [thetaHKSegMirror₃₆_eq_HKL₅₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₄₀ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₄₁ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₈ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKF₁₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₅ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₄₀ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₄₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₅₄_eq_HKL₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₅₄ R R' S S' = cyclicShiftMirrorThetaHKL₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₅₄ cyclicShiftMirrorThetaHKL₅₅ cyclicShiftMirrorThetaHKL₅₃ cyclicShiftMirrorThetaHKSeg₄₀ cyclicShiftMirrorThetaHKSeg₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₀_eq_HKL₅₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀ R R' S S' = cyclicShiftMirrorThetaHKL₅₅ R R' S S' := by
  rw [thetaHKFMirror₁₀_eq_HKL₅₄, thetaHKLMirror₅₄_eq_HKL₅₅]

/-- `HKD₉₉` with `HKF₁₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₆ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₄₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₅₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₅₀_eq_HKL₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₅₀ R R' S S' = cyclicShiftMirrorThetaHKL₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₅₀ cyclicShiftMirrorThetaHKL₅₆
  rw [thetaHKFMirror₁₀_eq_HKL₅₅_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₆ (R R' S S' : B) := whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S' S R)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₄₀ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₆x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₄₀ R R' S S') ≪≫ whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S' S R)).symm) _

theorem thetaHKPairMirror₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₆ R R' S S' = cyclicShiftMirrorThetaHKPair₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁g (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKPair₆ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₄₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₅₆_eq_HKF₁₁g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₅₆ R R' S S' = cyclicShiftMirrorThetaHKF₁₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₅₆ cyclicShiftMirrorThetaHKF₁₁g cyclicShiftMirrorThetaHKL₄₉ cyclicShiftMirrorThetaHKL₅₅ cyclicShiftMirrorThetaHKPair₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 6. -/
def cyclicShiftMirrorThetaHKF₁₁ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKPair₆x R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₄₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁g_eq_HKF₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁g R R' S S' = cyclicShiftMirrorThetaHKF₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁g cyclicShiftMirrorThetaHKF₁₁
  rw [thetaHKPairMirror₆_eq]

theorem thetaHKDMirror₉₉_eq_HKF₁₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₉ R R' S S' = cyclicShiftMirrorThetaHKF₁₁ R R' S S' := by
  rw [thetaHKDMirror₉₉_eq_HKL₅₀, thetaHKLMirror₅₀_eq_HKL₅₆, thetaHKLMirror₅₆_eq_HKF₁₁g, thetaHKFMirror₁₁g_eq_HKF₁₁]

/-- `HKD₁₀₀` with `HKD₉₉` replaced by `HKF₁₁`. -/
def cyclicShiftMirrorThetaHKD₁₀₄ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKF₁₁ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₀₀_eq_HKD₁₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₀₀ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₀₀ cyclicShiftMirrorThetaHKD₁₀₄
  rw [thetaHKDMirror₉₉_eq_HKF₁₁_d]

/-- `HKD₁₀₁` with `HKD₁₀₀` replaced by `HKD₁₀₄`. -/
def cyclicShiftMirrorThetaHKD₁₀₅ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S))) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₀₁_eq_HKD₁₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₀₁ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₀₁ cyclicShiftMirrorThetaHKD₁₀₅
  rw [thetaHKDMirror₁₀₀_eq_HKD₁₀₄]

/-- `HKD₁₀₂` with `HKD₁₀₁` replaced by `HKD₁₀₅`. -/
def cyclicShiftMirrorThetaHKD₁₀₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKD₁₀₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₀₂_eq_HKD₁₀₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₀₂ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₀₂ cyclicShiftMirrorThetaHKD₁₀₆
  rw [thetaHKDMirror₁₀₁_eq_HKD₁₀₅]

/-- `HKD₁₀₃` with `HKD₁₀₂` replaced by `HKD₁₀₆`. -/
def cyclicShiftMirrorThetaHKD₁₀₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₁₀₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₀₃_eq_HKD₁₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₀₃ R R' S S' = cyclicShiftMirrorThetaHKD₁₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₀₃ cyclicShiftMirrorThetaHKD₁₀₇
  rw [thetaHKDMirror₁₀₂_eq_HKD₁₀₆]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₄₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (tensorLeftIso₃₃ R' (hexS S' S R)) ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    cyclicShiftMirrorThetaHKN₁₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₄₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₃₈_eq_HKL₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₈ R R' S S' = cyclicShiftMirrorThetaHKL₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₈ cyclicShiftMirrorThetaHKL₅₇ cyclicShiftMirrorThetaHKSeg₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₃₈_eq_HKL₅₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₈ R R' S S' = cyclicShiftMirrorThetaHKL₅₇ R R' S S' := by
  rw [thetaHKSegMirror₃₈_eq_HKL₅₇]

/-- `HKSeg₄₁` with `HKSeg₃₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₈ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₅₇ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₄₁_eq_HKL₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₄₁ R R' S S' = cyclicShiftMirrorThetaHKL₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₄₁ cyclicShiftMirrorThetaHKL₅₈
  rw [thetaHKSegMirror₃₈_eq_HKL₅₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₄₃ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₄₂ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₅₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₄₃ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
