import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26eb

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 32

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 1: cancel (whiskerLeftEquivUnit R' (assocUnit S S' R)).symm with step 37 (right, 3 runs)
* reduction step 2: slide assocCounit R R' (S ⊗ S') after, then cancel; cancel (hexS R' (S ⊗ S') R).symm with step 37 (right, 2 runs)

Continued in Region6fT26ed.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKDMirror₂₃₆_eq_HKL₂₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₃₆ cyclicShiftMirrorThetaHKL₂₈₈ cyclicShiftMirrorThetaHKSeg₁₇₀ cyclicShiftMirrorThetaHKSeg₁₇₁ cyclicShiftMirrorThetaHKSeg₁₇₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₂₃₆_eq_HKL₂₈₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₈₈ R R' S S' := by
  rw [thetaHKDMirror₂₃₆_eq_HKL₂₈₈]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)) (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (cyclicShiftMirrorThetaHKPair₅₂Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKF₁₀₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₈₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R))) (whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₀₂_eq_HKL₂₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₂ cyclicShiftMirrorThetaHKL₂₈₉ cyclicShiftMirrorThetaHKPair₅₂x cyclicShiftMirrorThetaHKSeg₁₇₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₀₂_eq_HKL₂₈₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₈₉ R R' S S' := by
  rw [thetaHKFMirror₁₀₂_eq_HKL₂₈₉]

/-- `HKSeg₁₇₁` with `HKF₁₀₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKL₂₈₉ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) (assocInv R' (S ⊗ S') R) ≪≫ λ_ (assocInv R' (S ⊗ S') R)) (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₇₁_eq_HKL₂₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₁ cyclicShiftMirrorThetaHKL₂₉₀
  rw [thetaHKFMirror₁₀₂_eq_HKL₂₈₉_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₃ (R R' S S' : B) := whiskerLeftIso _ ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm) ≪≫ whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₃x (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _ ≪≫ whiskerLeftIso _ ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm)

theorem thetaHKPairMirror₅₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₃ R R' S S' = cyclicShiftMirrorThetaHKPair₅₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₃g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₇₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅₃ R R' S S') (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₉₀_eq_HKF₁₀₃g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₉₀ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₉₀ cyclicShiftMirrorThetaHKF₁₀₃g cyclicShiftMirrorThetaHKL₂₈₉ cyclicShiftMirrorThetaHKPair₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₁₀₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₇₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅₃x R R' S S') (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₃g_eq_HKF₁₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₃g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₃g cyclicShiftMirrorThetaHKF₁₀₃
  rw [thetaHKPairMirror₅₃_eq]

theorem thetaHKSegMirror₁₇₁_eq_HKF₁₀₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₁ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₃ R R' S S' := by
  rw [thetaHKSegMirror₁₇₁_eq_HKL₂₉₀, thetaHKLMirror₂₉₀_eq_HKF₁₀₃g, thetaHKFMirror₁₀₃g_eq_HKF₁₀₃]

/-- `HKL₂₈₈` with `HKSeg₁₇₁` replaced by `HKF₁₀₃`. -/
def cyclicShiftMirrorThetaHKD₂₃₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKF₁₀₃ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₂₈₈_eq_HKD₂₃₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₈₈ R R' S S' = cyclicShiftMirrorThetaHKD₂₃₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₈₈ cyclicShiftMirrorThetaHKD₂₃₈
  rw [thetaHKSegMirror₁₇₁_eq_HKF₁₀₃_d]

theorem thetaHKDMirror₂₃₆_eq_HKD₂₃₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₆ R R' S S' = cyclicShiftMirrorThetaHKD₂₃₈ R R' S S' := by
  rw [thetaHKDMirror₂₃₆_eq_HKL₂₈₈_cut, thetaHKLMirror₂₈₈_eq_HKD₂₃₈]

/-- `HKD₂₃₇` with `HKD₂₃₆` replaced by `HKD₂₃₈`. -/
def cyclicShiftMirrorThetaHKD₂₃₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₃₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₃₇_eq_HKD₂₃₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₇ R R' S S' = cyclicShiftMirrorThetaHKD₂₃₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₃₇ cyclicShiftMirrorThetaHKD₂₃₉
  rw [thetaHKDMirror₂₃₆_eq_HKD₂₃₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₇₃ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKF₁₀₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₀₃_eq_HKL₂₉₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₃ cyclicShiftMirrorThetaHKL₂₉₁ cyclicShiftMirrorThetaHKPair₅₃x cyclicShiftMirrorThetaHKSeg₁₇₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₀₃_eq_HKL₂₉₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₁ R R' S S' := by
  rw [thetaHKFMirror₁₀₃_eq_HKL₂₉₁]

/-- `HKD₂₃₈` with `HKF₁₀₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₂₉₁ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₃₈_eq_HKL₂₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₃₈ cyclicShiftMirrorThetaHKL₂₉₂
  rw [thetaHKFMirror₁₀₃_eq_HKL₂₉₁_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₄ (R R' S S' : B) := whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (assocCounit R R' (S ⊗ S')))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₄x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (assocCounit R R' (S ⊗ S'))) ≪≫ whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm) _

theorem thetaHKPairMirror₅₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₄ R R' S S' = cyclicShiftMirrorThetaHKPair₅₄x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₄g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHKPair₅₄ R R' S S' ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₉₂_eq_HKF₁₀₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₉₂ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₉₂ cyclicShiftMirrorThetaHKF₁₀₄g cyclicShiftMirrorThetaHKL₂₉₁ cyclicShiftMirrorThetaHKSeg₁₇₂ cyclicShiftMirrorThetaHKPair₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₁₀₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHKPair₅₄x R R' S S' ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₄g_eq_HKF₁₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₄g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₄g cyclicShiftMirrorThetaHKF₁₀₄
  rw [thetaHKPairMirror₅₄_eq]

theorem thetaHKDMirror₂₃₈_eq_HKF₁₀₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₈ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₄ R R' S S' := by
  rw [thetaHKDMirror₂₃₈_eq_HKL₂₉₂, thetaHKLMirror₂₉₂_eq_HKF₁₀₄g, thetaHKFMirror₁₀₄g_eq_HKF₁₀₄]

/-- `HKD₂₃₉` with `HKD₂₃₈` replaced by `HKF₁₀₄`. -/
def cyclicShiftMirrorThetaHKD₂₄₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₁₀₄ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₃₉_eq_HKD₂₄₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₃₉ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₃₉ cyclicShiftMirrorThetaHKD₂₄₀
  rw [thetaHKDMirror₂₃₈_eq_HKF₁₀₄_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₆ (R R' S S' : B) := ((whiskerLeftEquivUnit R' (assocUnit S S' R)).symm) ≪≫ (whiskerLeftEquivUnit R' (assocUnit S S' R))

theorem thetaHKPairCMirror₃₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₅g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (assocCounit R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPairC₃₆ R R' S S') (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₀₄_eq_HKF₁₀₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₄ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₄ cyclicShiftMirrorThetaHKF₁₀₅g cyclicShiftMirrorThetaHKPair₅₄x cyclicShiftMirrorThetaHKPairC₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₁₀₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (assocCounit R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R))) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₅g_eq_HKF₁₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₅g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₅g cyclicShiftMirrorThetaHKF₁₀₅
  rw [thetaHKPairCMirror₃₆_eq]

theorem thetaHKFMirror₁₀₄_eq_HKF₁₀₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₄ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₅ R R' S S' := by
  rw [thetaHKFMirror₁₀₄_eq_HKF₁₀₅g, thetaHKFMirror₁₀₅g_eq_HKF₁₀₅]

/-- `HKD₂₄₀` with `HKF₁₀₄` replaced by `HKF₁₀₅`. -/
def cyclicShiftMirrorThetaHKD₂₄₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₁₀₅ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₀_eq_HKD₂₄₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₀ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₀ cyclicShiftMirrorThetaHKD₂₄₁
  rw [thetaHKFMirror₁₀₄_eq_HKF₁₀₅_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKF₁₀₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (assocCounit R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₀₅_eq_HKL₂₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₅ cyclicShiftMirrorThetaHKL₂₉₃ cyclicShiftMirrorThetaHKSeg₁₇₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₀₅_eq_HKL₂₉₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₃ R R' S S' := by
  rw [thetaHKFMirror₁₀₅_eq_HKL₂₉₃]

/-- `HKD₂₄₁` with `HKF₁₀₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₉₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₁_eq_HKL₂₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₁ cyclicShiftMirrorThetaHKL₂₉₄
  rw [thetaHKFMirror₁₀₅_eq_HKL₂₉₃_cut]

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₆g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₅ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (assocCounit R R' (S ⊗ S')) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₉₄_eq_HKF₁₀₆g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₉₄ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₉₄ cyclicShiftMirrorThetaHKF₁₀₆g cyclicShiftMirrorThetaHKL₂₉₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₁₀₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₅ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (α_ (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assocInv R R' (S ⊗ S')) ((assocUnit R R' (S ⊗ S')).symm) ≪≫ ρ_ (assocInv R R' (S ⊗ S')) ≪≫ (λ_ (assocInv R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₆g_eq_HKF₁₀₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₆g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₆g cyclicShiftMirrorThetaHKF₁₀₆
  rw [show whiskerRightIso (assocCounit R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) = α_ (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assocInv R R' (S ⊗ S')) ((assocUnit R R' (S ⊗ S')).symm) ≪≫ ρ_ (assocInv R R' (S ⊗ S')) ≪≫ (λ_ (assocInv R R' (S ⊗ S'))).symm from whiskerRightIso_unit_symm_eq_of_triangle ((assocCounit R R' (S ⊗ S')).symm) ((assocUnit R R' (S ⊗ S')).symm) ((by have h := (assocInvAdj R R' (S ⊗ S')).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) ((𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerLeftEquivCounit R' (assocCounit R S S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₆ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ((hexS R' (S ⊗ S') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₇₃_eq_HKL₂₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₃ cyclicShiftMirrorThetaHKL₂₉₅ cyclicShiftMirrorThetaHKPair₅₂Y cyclicShiftMirrorThetaHKSeg₁₇₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₇₃_eq_HKL₂₉₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₅ R R' S S' := by
  rw [thetaHKSegMirror₁₇₃_eq_HKL₂₉₅]

/-- `HKSeg₁₇₄` with `HKSeg₁₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKL₂₉₅ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₇₄_eq_HKL₂₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₄ cyclicShiftMirrorThetaHKL₂₉₆
  rw [thetaHKSegMirror₁₇₃_eq_HKL₂₉₅_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₅ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ((hexS R' (S ⊗ S') R).symm)) ≪≫ whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₅x (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ((hexS R' (S ⊗ S') R).symm))

theorem thetaHKPairMirror₅₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₅ R R' S S' = cyclicShiftMirrorThetaHKPair₅₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₇g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₆ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    cyclicShiftMirrorThetaHKPair₅₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₉₆_eq_HKF₁₀₇g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₉₆ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₉₆ cyclicShiftMirrorThetaHKF₁₀₇g cyclicShiftMirrorThetaHKL₂₉₅ cyclicShiftMirrorThetaHKPair₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₁₀₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₆ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    cyclicShiftMirrorThetaHKPair₅₅x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₇g_eq_HKF₁₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₇g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₇g cyclicShiftMirrorThetaHKF₁₀₇
  rw [thetaHKPairMirror₅₅_eq]

theorem thetaHKSegMirror₁₇₄_eq_HKF₁₀₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₄ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₇ R R' S S' := by
  rw [thetaHKSegMirror₁₇₄_eq_HKL₂₉₆, thetaHKLMirror₂₉₆_eq_HKF₁₀₇g, thetaHKFMirror₁₀₇g_eq_HKF₁₀₇]

/-- `HKSeg₁₇₅` with `HKSeg₁₇₄` replaced by `HKF₁₀₇`. -/
def cyclicShiftMirrorThetaHKD₂₄₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKF₁₀₇ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₇₅_eq_HKD₂₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₅ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₅ cyclicShiftMirrorThetaHKD₂₄₂
  rw [thetaHKSegMirror₁₇₄_eq_HKF₁₀₇_d]

end BraidedMonoidalBicategory
end Cattrace
