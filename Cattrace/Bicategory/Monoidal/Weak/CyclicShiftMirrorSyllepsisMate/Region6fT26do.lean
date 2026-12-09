import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dn

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 18

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 19: exchange blocks [50,85) and [85,86) (L) to enable a cancellation
* reduction step 20: cancel (assocUnit R' (S ⊗ S') R).symm with step 51 (right, 1 runs)

Continued in Region6fT26dp.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₄₇_eq_HKL₁₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄₇ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₄₇ cyclicShiftMirrorThetaHKL₁₆₁ cyclicShiftMirrorThetaHKSeg₁₀₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₄₇_eq_HKL₁₆₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄₇ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₁ R R' S S' := by
  rw [thetaHKFMirror₄₇_eq_HKL₁₆₁]

/-- `HKD₁₆₀` with `HKF₄₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₂ (R R' S S' : B) :
    assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₈₄ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKL₁₆₁ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₆₀_eq_HKL₁₆₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₆₀ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₆₀ cyclicShiftMirrorThetaHKL₁₆₂
  rw [thetaHKFMirror₄₇_eq_HKL₁₆₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₁ (R R' S S' : B) :
    assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₈₄ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKSeg₆₈ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKD₁₆₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₃ (R R' S S' : B) :
    assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₁ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKSeg₉₉ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₆₂_eq_HKL₁₆₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₆₂ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₆₂ cyclicShiftMirrorThetaHKL₁₆₃ cyclicShiftMirrorThetaHKL₁₆₁ cyclicShiftMirrorThetaHKSeg₁₀₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₁₆₀_eq_HKL₁₆₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₆₀ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₃ R R' S S' := by
  rw [thetaHKDMirror₁₆₀_eq_HKL₁₆₂, thetaHKLMirror₁₆₂_eq_HKL₁₆₃]

/-- `HKD₁₆₁` with `HKD₁₆₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₁₆₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₈₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₆₁_eq_HKL₁₆₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₆₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₆₁ cyclicShiftMirrorThetaHKL₁₆₄
  rw [thetaHKDMirror₁₆₀_eq_HKL₁₆₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S')) ≪⊗≫
    hexS (R' ⊗ S) S' R ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₈₀_eq_HKL₁₆₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₀ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₈₀ cyclicShiftMirrorThetaHKL₁₆₅ cyclicShiftMirrorThetaHKSeg₇₉ cyclicShiftMirrorThetaHKSeg₁₀₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₈₀_eq_HKL₁₆₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₀ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₅ R R' S S' := by
  rw [thetaHKSegMirror₈₀_eq_HKL₁₆₅]

/-- `HKSeg₈₁` with `HKSeg₈₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₁₆₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₈₁_eq_HKL₁₆₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₈₁ cyclicShiftMirrorThetaHKL₁₆₆
  rw [thetaHKSegMirror₈₀_eq_HKL₁₆₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₆₆_eq_HKL₁₆₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₆₆ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₆₆ cyclicShiftMirrorThetaHKL₁₆₇ cyclicShiftMirrorThetaHKL₁₆₅ cyclicShiftMirrorThetaHKSeg₁₀₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₈₁_eq_HKL₁₆₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₇ R R' S S' := by
  rw [thetaHKSegMirror₈₁_eq_HKL₁₆₆, thetaHKLMirror₁₆₆_eq_HKL₁₆₇]

/-- `HKSeg₈₃` with `HKSeg₈₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₁₆₇ R R' S S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₈₃_eq_HKL₁₆₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₃ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₈₃ cyclicShiftMirrorThetaHKL₁₆₈
  rw [thetaHKSegMirror₈₁_eq_HKL₁₆₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₃ R R' S S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) ((assocInv R' S S' ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S) ⊗ S') R ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₆₈_eq_HKL₁₆₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₆₈ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₆₈ cyclicShiftMirrorThetaHKL₁₆₉ cyclicShiftMirrorThetaHKL₁₆₇ cyclicShiftMirrorThetaHKSeg₁₀₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₈₃_eq_HKL₁₆₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₃ R R' S S' = cyclicShiftMirrorThetaHKL₁₆₉ R R' S S' := by
  rw [thetaHKSegMirror₈₃_eq_HKL₁₆₈, thetaHKLMirror₁₆₈_eq_HKL₁₆₉]

/-- `HKD₁₆₁` with `HKSeg₈₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₁₆₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₁₆₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₁₆₄_eq_HKL₁₇₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₆₄ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₆₄ cyclicShiftMirrorThetaHKL₁₇₀
  rw [thetaHKSegMirror₈₃_eq_HKL₁₆₉_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₂₅ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₉₉ R R' S S') ≪≫ whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₂₅x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₉₉ R R' S S')

theorem thetaHKPairMirror₂₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂₅ R R' S S' = cyclicShiftMirrorThetaHKPair₂₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 19 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₄₈g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₁ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₅ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₇₀_eq_HKF₄₈g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₇₀ R R' S S' = cyclicShiftMirrorThetaHKF₄₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₇₀ cyclicShiftMirrorThetaHKF₄₈g cyclicShiftMirrorThetaHKL₁₆₃ cyclicShiftMirrorThetaHKL₁₆₉ cyclicShiftMirrorThetaHKPair₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 19. -/
def cyclicShiftMirrorThetaHKF₄₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₁ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₅x R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₄₈g_eq_HKF₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄₈g R R' S S' = cyclicShiftMirrorThetaHKF₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₄₈g cyclicShiftMirrorThetaHKF₄₈
  rw [thetaHKPairMirror₂₅_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≅
      assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) ((assocCounit R' (S' ⊗ S) R).symm) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (assoc R' (S' ⊗ S) R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₁ (R R' S S' : B) :
    assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≅
      ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso ((assocUnit R' (S ⊗ S') R).symm) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S) (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₈₄_eq_HKL₁₇₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₄ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₈₄ cyclicShiftMirrorThetaHKL₁₇₁ vmate cyclicShiftMirrorThetaHKSeg₁₀₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₈₄_eq_HKL₁₇₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₈₄ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₁ R R' S S' := by
  rw [thetaHKSegMirror₈₄_eq_HKL₁₇₁]

/-- `HKSeg₁₀₁` with `HKSeg₈₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₂ (R R' S S' : B) :
    assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₁₇₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKSeg₆₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₀₁_eq_HKL₁₇₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₀₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₀₁ cyclicShiftMirrorThetaHKL₁₇₂
  rw [thetaHKSegMirror₈₄_eq_HKL₁₇₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₆ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₆₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₀₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₃ (R R' S S' : B) :
    assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerRightIso ((assocUnit R' (S ⊗ S') R).symm) (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKSeg₁₀₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₇₂_eq_HKL₁₇₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₇₂ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₇₂ cyclicShiftMirrorThetaHKL₁₇₃ cyclicShiftMirrorThetaHKL₁₇₁ cyclicShiftMirrorThetaHKSeg₁₀₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₀₁_eq_HKL₁₇₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₀₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₃ R R' S S' := by
  rw [thetaHKSegMirror₁₀₁_eq_HKL₁₇₂, thetaHKLMirror₁₇₂_eq_HKL₁₇₃]

/-- `HKF₄₈` with `HKSeg₁₀₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₁₇₃ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₅x R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₄₈_eq_HKL₁₇₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄₈ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₄₈ cyclicShiftMirrorThetaHKL₁₇₄
  rw [thetaHKSegMirror₁₀₁_eq_HKL₁₇₃_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₂₆Y (R R' S S' : B) :
    ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKSeg₁₀₆ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₂₆ (R R' S S' : B) := whiskerRightIso ((assocUnit R' (S ⊗ S') R).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₂₆Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₂₆x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₂₆Y R R' S S') ≪≫ whiskerRightIso ((assocUnit R' (S ⊗ S') R).symm) _

theorem thetaHKPairMirror₂₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂₆ R R' S S' = cyclicShiftMirrorThetaHKPair₂₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₄₉g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₆ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₇₄_eq_HKF₄₉g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₇₄ R R' S S' = cyclicShiftMirrorThetaHKF₄₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₇₄ cyclicShiftMirrorThetaHKF₄₉g cyclicShiftMirrorThetaHKL₁₇₃ cyclicShiftMirrorThetaHKPair₂₅x cyclicShiftMirrorThetaHKPair₂₆ cyclicShiftMirrorThetaHKPair₂₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 20. -/
def cyclicShiftMirrorThetaHKF₄₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂₆x R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₄₉g_eq_HKF₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄₉g R R' S S' = cyclicShiftMirrorThetaHKF₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₄₉g cyclicShiftMirrorThetaHKF₄₉
  rw [thetaHKPairMirror₂₆_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₇ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₅ (R R' S S' : B) :
    braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' (S ⊗ S') R) (braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHKSeg₁₀₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₁_eq_HKL₁₇₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₁ cyclicShiftMirrorThetaHKL₁₇₅ cyclicShiftMirrorThetaHKSeg₁₀₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₁_eq_HKL₁₇₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₁ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₅ R R' S S' := by
  rw [thetaHKSegMirror₁₁_eq_HKL₁₇₅]

/-- `HKSeg₉₂` with `HKSeg₁₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₆ (R R' S S' : B) :
    braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₁₇₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S) S').symm) (assoc R (R' ⊗ S) S')) ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (pentRev R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (hexS R' (S ⊗ S') R) (assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₉₂_eq_HKL₁₇₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₉₂ R R' S S' = cyclicShiftMirrorThetaHKL₁₇₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₉₂ cyclicShiftMirrorThetaHKL₁₇₆
  rw [thetaHKSegMirror₁₁_eq_HKL₁₇₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₀₈ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S) S').symm) (assoc R (R' ⊗ S) S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (pentRev R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (hexS R' (S ⊗ S') R) (assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₉₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇₇ (R R' S S' : B) :
    braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R' (S ⊗ S') R) (braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHKSeg₁₀₈ R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
