import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dr

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 22

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 24: slide (whiskerRightEquivUnit (assocUnit R' S' R) S).symm before, then cancel; cancel (tensorRightIso₃₃ (hexS R' S' R) S).symm with step 11 (right, 1 runs)
* reduction step 25: exchange blocks [69,80) and [80,81) (R) to enable a cancellation
* reduction step 26: slide whiskerRightEquivUnit (assocUnit R' S R) S' before, then cancel; cancel (tensorRightIso₃₃ (hexS R' S R) S').symm with step 81 (right, 1 runs)

Continued in Region6fT26dt.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₀₇_eq_HKF₆₀g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₀₇ R R' S S' = cyclicShiftMirrorThetaHKF₆₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₀₇ cyclicShiftMirrorThetaHKF₆₀g cyclicShiftMirrorThetaHKPair₃₀x cyclicShiftMirrorThetaHKL₂₀₆ cyclicShiftMirrorThetaHKPairC₂₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 24. -/
def cyclicShiftMirrorThetaHKF₆₀ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (Iso.refl (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₀g_eq_HKF₆₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₀g R R' S S' = cyclicShiftMirrorThetaHKF₆₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₀g cyclicShiftMirrorThetaHKF₆₀
  rw [thetaHKPairCMirror₂₂_eq]

theorem thetaHKFMirror₅₉_eq_HKF₆₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₅₉ R R' S S' = cyclicShiftMirrorThetaHKF₆₀ R R' S S' := by
  rw [thetaHKFMirror₅₉_eq_HKL₂₀₇, thetaHKLMirror₂₀₇_eq_HKF₆₀g, thetaHKFMirror₆₀g_eq_HKF₆₀]

/-- `HKD₁₆₉` with `HKF₅₉` replaced by `HKF₆₀`. -/
def cyclicShiftMirrorThetaHKD₁₇₂ (R R' S S' : B) :
    ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKF₆₀ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₆₉_eq_HKD₁₇₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₆₉ R R' S S' = cyclicShiftMirrorThetaHKD₁₇₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₆₉ cyclicShiftMirrorThetaHKD₁₇₂
  rw [thetaHKFMirror₅₉_eq_HKF₆₀_d]

/-- `HKD₁₇₀` with `HKD₁₆₉` replaced by `HKD₁₇₂`. -/
def cyclicShiftMirrorThetaHKD₁₇₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₁₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₇₀_eq_HKD₁₇₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₀ R R' S S' = cyclicShiftMirrorThetaHKD₁₇₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₀ cyclicShiftMirrorThetaHKD₁₇₃
  rw [thetaHKDMirror₁₆₉_eq_HKD₁₇₂]

/-- `HKD₁₇₁` with `HKD₁₇₀` replaced by `HKD₁₇₃`. -/
def cyclicShiftMirrorThetaHKD₁₇₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₈Y R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S'))) ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (cyclicShiftMirrorThetaHKSeg₁₂₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₇₁_eq_HKD₁₇₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₁ R R' S S' = cyclicShiftMirrorThetaHKD₁₇₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₁ cyclicShiftMirrorThetaHKD₁₇₄
  rw [thetaHKDMirror₁₇₀_eq_HKD₁₇₃]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₂₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (pentRev R' S R S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (𝟙 S) (braid S' R) ≪≫ whiskerLeftIso (assocInv R' S (S' ⊗ R)) (tensorIdLeft R' S (braid S' R))) (assocInv (R' ⊗ S) R S') ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₁₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₀₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') ((tensorRightIso₃₃ (hexS R' S R) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₅ R R' S S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₁₇_eq_HKL₂₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₁₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₁₇ cyclicShiftMirrorThetaHKL₂₀₈ cyclicShiftMirrorThetaHKSeg₁₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₁₇_eq_HKL₂₀₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₁₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₀₈ R R' S S' := by
  rw [thetaHKSegMirror₁₁₇_eq_HKL₂₀₈]

/-- `HKSeg₁₁₈` with `HKSeg₁₁₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₀₉ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉₃ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₀₈ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₁₈_eq_HKL₂₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₁₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₁₈ cyclicShiftMirrorThetaHKL₂₀₉
  rw [thetaHKSegMirror₁₁₇_eq_HKL₂₀₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₂₆ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉₃ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S R) S').symm) ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₀ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₅ R R' S S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₀₉_eq_HKL₂₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₀₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₀₉ cyclicShiftMirrorThetaHKL₂₁₀ cyclicShiftMirrorThetaHKL₂₀₈ cyclicShiftMirrorThetaHKSeg₁₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₁₈_eq_HKL₂₁₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₁₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₀ R R' S S' := by
  rw [thetaHKSegMirror₁₁₈_eq_HKL₂₀₉, thetaHKLMirror₂₀₉_eq_HKL₂₁₀]

/-- `HKD₁₇₃` with `HKSeg₁₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₁₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₇₃_eq_HKL₂₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₃ cyclicShiftMirrorThetaHKL₂₁₁
  rw [thetaHKSegMirror₁₁₈_eq_HKL₂₁₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₂₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₆ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKD₁₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₅ R R' S S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₁₁_eq_HKL₂₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₁₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₁₁ cyclicShiftMirrorThetaHKL₂₁₂ cyclicShiftMirrorThetaHKL₂₁₀ cyclicShiftMirrorThetaHKSeg₁₂₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₁₇₃_eq_HKL₂₁₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₂ R R' S S' := by
  rw [thetaHKDMirror₁₇₃_eq_HKL₂₁₁, thetaHKLMirror₂₁₁_eq_HKL₂₁₂]

/-- `HKD₁₇₄` with `HKD₁₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₁₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₈Y R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S'))) ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (cyclicShiftMirrorThetaHKSeg₁₂₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₇₄_eq_HKL₂₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₄ cyclicShiftMirrorThetaHKL₂₁₃
  rw [thetaHKDMirror₁₇₃_eq_HKL₂₁₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₃₁X (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₂₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₈Y R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₃₁ (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁X R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerRightEquivUnit (assocUnit R' S R) S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₃₁x (R R' S S' : B) := whiskerLeftIso _ (whiskerRightEquivUnit (assocUnit R' S R) S') ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁X R R' S S') _

theorem thetaHKPairMirror₃₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₁ R R' S S' = cyclicShiftMirrorThetaHKPair₃₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆₁g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁ R R' S S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₁₃_eq_HKF₆₁g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₁₃ R R' S S' = cyclicShiftMirrorThetaHKF₆₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₁₃ cyclicShiftMirrorThetaHKF₆₁g cyclicShiftMirrorThetaHKL₂₁₂ cyclicShiftMirrorThetaHKSeg₁₂₅ pentRev fullMate compUnit₂ cyclicShiftMirrorThetaHKSeg₁₂₀ cyclicShiftMirrorThetaHKPair₃₁ cyclicShiftMirrorThetaHKPair₃₁X cyclicShiftMirrorThetaHKSeg₁₂₅ pentRev fullMate compUnit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 25. -/
def cyclicShiftMirrorThetaHKF₆₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁x R R' S S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₁g_eq_HKF₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₁g R R' S S' = cyclicShiftMirrorThetaHKF₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₁g cyclicShiftMirrorThetaHKF₆₁
  rw [thetaHKPairMirror₃₁_eq]

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆₂g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (λ_ ((assocInv R' S R ⊗ₘ 𝟙 S')) ≪≫ (ρ_ ((assocInv R' S R ⊗ₘ 𝟙 S'))).symm ≪≫ whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightEquivUnit (assocUnit R' S R) S') ≪≫ (α_ ((assocInv R' S R ⊗ₘ 𝟙 S')) ((assoc R' S R ⊗ₘ 𝟙 S')) ((assocInv R' S R ⊗ₘ 𝟙 S'))).symm) ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁X R R' S S') ((assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₆₁_eq_HKF₆₂g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₁ R R' S S' = cyclicShiftMirrorThetaHKF₆₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₁ cyclicShiftMirrorThetaHKF₆₂g cyclicShiftMirrorThetaHKPair₃₁x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26. -/
def cyclicShiftMirrorThetaHKF₆₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) ((assocInv R' S R ⊗ₘ 𝟙 S'))) ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁X R R' S S') ((assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₂g_eq_HKF₆₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₂g R R' S S' = cyclicShiftMirrorThetaHKF₆₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₂g cyclicShiftMirrorThetaHKF₆₂
  rw [show λ_ ((assocInv R' S R ⊗ₘ 𝟙 S')) ≪≫ (ρ_ ((assocInv R' S R ⊗ₘ 𝟙 S'))).symm ≪≫ whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightEquivUnit (assocUnit R' S R) S') ≪≫ (α_ ((assocInv R' S R ⊗ₘ 𝟙 S')) ((assoc R' S R ⊗ₘ 𝟙 S')) ((assocInv R' S R ⊗ₘ 𝟙 S'))).symm = whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) ((assocInv R' S R ⊗ₘ 𝟙 S')) from (whiskerRightIso_unit_eq_of_triangle ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) ((whiskerRightEquivUnit (assocUnit R' S R) S').symm) (whiskerRightEquiv_assocCounit_inv_assocUnit_inv_left R' S R S')).symm]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₂₈ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉₃ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₄ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S R) S').symm) ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₂₆_eq_HKL₂₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₆ cyclicShiftMirrorThetaHKL₂₁₄ cyclicShiftMirrorThetaHKSeg₁₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₆_eq_HKL₂₁₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₄ R R' S S' := by
  rw [thetaHKSegMirror₁₂₆_eq_HKL₂₁₄]

/-- `HKSeg₁₂₇` with `HKSeg₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₁₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₂₇_eq_HKL₂₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₇ cyclicShiftMirrorThetaHKL₂₁₅
  rw [thetaHKSegMirror₁₂₆_eq_HKL₂₁₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₂₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso ((tensorRightIso₃₃ (hexS R' S R) S').symm) ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₁₅_eq_HKL₂₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₁₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₁₅ cyclicShiftMirrorThetaHKL₂₁₆ cyclicShiftMirrorThetaHKL₂₁₄ cyclicShiftMirrorThetaHKSeg₁₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₇_eq_HKL₂₁₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₆ R R' S S' := by
  rw [thetaHKSegMirror₁₂₇_eq_HKL₂₁₅, thetaHKLMirror₂₁₅_eq_HKL₂₁₆]

/-- `HKF₆₂` with `HKSeg₁₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₁₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) ((assocInv R' S R ⊗ₘ 𝟙 S'))) ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₁X R R' S S') ((assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₂_eq_HKL₂₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₂ cyclicShiftMirrorThetaHKL₂₁₇
  rw [thetaHKSegMirror₁₂₇_eq_HKL₂₁₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S R S')) (assocInv R' S (R ⊗ S'))) ≪⊗≫
    (assocInvNat (𝟙 R') (𝟙 S) (braid S' R) ≪≫ whiskerLeftIso (assocInv R' S (S' ⊗ R)) (tensorIdLeft R' S (braid S' R))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (assocUnit (R' ⊗ S) R S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S R) S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (assocCounit R' (S ⊗ R) S') ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S') (assocInv (R' ⊗ S) R S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₂₅_eq_HKL₂₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₅ cyclicShiftMirrorThetaHKL₂₁₈ pentRev fullMate compUnit₂ compCounit₂ cyclicShiftMirrorThetaHKSeg₁₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₅_eq_HKL₂₁₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₁₈ R R' S S' := by
  rw [thetaHKSegMirror₁₂₅_eq_HKL₂₁₈]

/-- `HKPair₃₁X` with `HKSeg₁₂₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKL₂₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₈Y R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') ≪⊗≫
    Iso.refl _

theorem thetaHKPairMirror₃₁X_eq_HKL₂₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₁X R R' S S' = cyclicShiftMirrorThetaHKL₂₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKPair₃₁X cyclicShiftMirrorThetaHKL₂₁₉
  rw [thetaHKSegMirror₁₂₅_eq_HKL₂₁₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₈Y R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) ≪⊗≫
    Iso.refl _

/-- `HKPair₃₁X` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (assocUnit (R' ⊗ S) R S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S R) S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (assocCounit R' (S ⊗ R) S') ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
