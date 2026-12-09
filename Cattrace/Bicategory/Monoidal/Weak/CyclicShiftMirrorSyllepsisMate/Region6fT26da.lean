import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26cz

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 4

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 1: cancel assocCounit R (R' ⊗ S') S with step 18 (right, 1 runs)
* reduction step 2: cancel whiskerRightEquivCounit (assocCounit R R' S') S with step 17 (right, 1 runs)
* reduction step 3: cancel (assocUnit (R' ⊗ S') S R).symm with step 16 (left, 1 runs)

Continued in Region6fT26db.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `HKD₇₅` with `HKD₇₄` replaced by `HKD₇₉`. -/
def cyclicShiftMirrorThetaHKD₈₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKD₇₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₇₅_eq_HKD₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₅ R R' S S' = cyclicShiftMirrorThetaHKD₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₇₅ cyclicShiftMirrorThetaHKD₈₀
  rw [thetaHKDMirror₇₄_eq_HKD₇₉]

/-- `HKD₇₆` with `HKD₇₅` replaced by `HKD₈₀`. -/
def cyclicShiftMirrorThetaHKD₈₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₈₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₇₆_eq_HKD₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₆ R R' S S' = cyclicShiftMirrorThetaHKD₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₇₆ cyclicShiftMirrorThetaHKD₈₁
  rw [thetaHKDMirror₇₅_eq_HKD₈₀]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇ (R R' S S' : B) :
    (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≅
      (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S' R ⊗ₘ 𝟙 S)) ((tensorRightIso₃₃ (hexS R' S' R) S).symm) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S' R) S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HMPair₄₅X` cut into segments. -/
def cyclicShiftMirrorThetaHKL₉ (R R' S S' : B) :
    (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≅
      (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S)) (whiskerRightEquivCounit (assocCounit R R' S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHMPairMirror₄₅X_eq_HKL₉ (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₄₅X R R' S S' = cyclicShiftMirrorThetaHKL₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHMPair₄₅X cyclicShiftMirrorThetaHKL₉ cyclicShiftMirrorThetaHKSeg₁₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHMPairMirror₄₅X_eq_HKL₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHMPair₄₅X R R' S S' = cyclicShiftMirrorThetaHKL₉ R R' S S' := by
  rw [thetaHMPairMirror₄₅X_eq_HKL₉]

/-- `HKD₇₉` with `HMPair₄₅X` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKL₉ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₇₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₇₉_eq_HKL₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₉ R R' S S' = cyclicShiftMirrorThetaHKL₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₇₉ cyclicShiftMirrorThetaHKL₁₀
  rw [thetaHMPairMirror₄₅X_eq_HKL₉_cut]

/-- `HKPair₁Y` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₁ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    (assocUnit (R' ⊗ S') S R).symm ≪⊗≫
    whiskerRightEquivUnit (assocUnit R' S' S) R ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((assocInv R' S' S ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPairMirror₁Y_eq_HKL₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₁Y R R' S S' = cyclicShiftMirrorThetaHKL₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKPair₁Y cyclicShiftMirrorThetaHKL₁₁ cyclicShiftMirrorThetaHKSeg₁₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPairMirror₁Y_eq_HKL₁₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₁Y R R' S S' = cyclicShiftMirrorThetaHKL₁₁ R R' S S' := by
  rw [thetaHKPairMirror₁Y_eq_HKL₁₁]

/-- `HKF₂` with `HKPair₁Y` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₂ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₁₁ R R' S S') (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R) (Iso.refl (assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₂_eq_HKL₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₂ R R' S S' = cyclicShiftMirrorThetaHKL₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₂ cyclicShiftMirrorThetaHKL₁₂
  rw [thetaHKPairMirror₁Y_eq_HKL₁₁_cut]

/-- `HKF₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₃ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S' S) R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₂_eq_HKL₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₂ R R' S S' = cyclicShiftMirrorThetaHKL₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₂ cyclicShiftMirrorThetaHKL₁₃ cyclicShiftMirrorThetaHKL₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₂_eq_HKL₁₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₂ R R' S S' = cyclicShiftMirrorThetaHKL₁₃ R R' S S' := by
  rw [thetaHKFMirror₂_eq_HKL₁₂, thetaHKLMirror₁₂_eq_HKL₁₃]

/-- `HKD₇₇` with `HKF₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₄ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₁₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKN₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₅₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₇₇_eq_HKL₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₇ R R' S S' = cyclicShiftMirrorThetaHKL₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₇₇ cyclicShiftMirrorThetaHKL₁₄
  rw [thetaHKFMirror₂_eq_HKL₁₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKN₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKD₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₅ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S' S) R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKSeg₁₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₄_eq_HKL₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₄ R R' S S' = cyclicShiftMirrorThetaHKL₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₄ cyclicShiftMirrorThetaHKL₁₅ cyclicShiftMirrorThetaHKL₁₃ cyclicShiftMirrorThetaHKSeg₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₇₇_eq_HKL₁₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₇ R R' S S' = cyclicShiftMirrorThetaHKL₁₅ R R' S S' := by
  rw [thetaHKDMirror₇₇_eq_HKL₁₄, thetaHKLMirror₁₄_eq_HKL₁₅]

/-- `HKD₇₈` with `HKD₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₆ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₁₅ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₇₈_eq_HKL₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₈ R R' S S' = cyclicShiftMirrorThetaHKL₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₇₈ cyclicShiftMirrorThetaHKL₁₆
  rw [thetaHKDMirror₇₇_eq_HKL₁₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HKD₇₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₇ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S' S) R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₆_eq_HKL₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₆ R R' S S' = cyclicShiftMirrorThetaHKL₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₆ cyclicShiftMirrorThetaHKL₁₇ cyclicShiftMirrorThetaHKL₁₅ cyclicShiftMirrorThetaHKSeg₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₇₈_eq_HKL₁₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₈ R R' S S' = cyclicShiftMirrorThetaHKL₁₇ R R' S S' := by
  rw [thetaHKDMirror₇₈_eq_HKL₁₆, thetaHKLMirror₁₆_eq_HKL₁₇]

/-- `HKD₇₉` with `HKD₇₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₈ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKL₉ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₁₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₁₀_eq_HKL₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₀ R R' S S' = cyclicShiftMirrorThetaHKL₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₀ cyclicShiftMirrorThetaHKL₁₈
  rw [thetaHKDMirror₇₈_eq_HKL₁₇_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₂Y (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) ((hexS (R' ⊗ S') S R).symm) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S' S) R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₂ (R R' S S' : B) := whiskerLeftIso _ (whiskerRightEquivCounit (assocCounit R R' S') S) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKPair₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKPair₂Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerRightEquivCounit (assocCounit R R' S') S)

theorem thetaHKPairMirror₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂ R R' S S' = cyclicShiftMirrorThetaHKPair₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₃g (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₁₈_eq_HKF₃g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₁₈ R R' S S' = cyclicShiftMirrorThetaHKF₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₁₈ cyclicShiftMirrorThetaHKF₃g cyclicShiftMirrorThetaHKL₉ cyclicShiftMirrorThetaHKL₁₇ cyclicShiftMirrorThetaHKPair₂ cyclicShiftMirrorThetaHKPair₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₃ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂x R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₃g_eq_HKF₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₃g R R' S S' = cyclicShiftMirrorThetaHKF₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₃g cyclicShiftMirrorThetaHKF₃
  rw [thetaHKPairMirror₂_eq]

theorem thetaHKDMirror₇₉_eq_HKF₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHKD₇₉ R R' S S' = cyclicShiftMirrorThetaHKF₃ R R' S S' := by
  rw [thetaHKDMirror₇₉_eq_HKL₁₀, thetaHKLMirror₁₀_eq_HKL₁₈, thetaHKLMirror₁₈_eq_HKF₃g, thetaHKFMirror₃g_eq_HKF₃]

/-- `HKD₈₀` with `HKD₇₉` replaced by `HKF₃`. -/
def cyclicShiftMirrorThetaHKD₈₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKF₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₀_eq_HKD₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₀ R R' S S' = cyclicShiftMirrorThetaHKD₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₀ cyclicShiftMirrorThetaHKD₈₂
  rw [thetaHKDMirror₇₉_eq_HKF₃_d]

/-- `HKD₈₁` with `HKD₈₀` replaced by `HKD₈₂`. -/
def cyclicShiftMirrorThetaHKD₈₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₈₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₁_eq_HKD₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₁ R R' S S' = cyclicShiftMirrorThetaHKD₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₁ cyclicShiftMirrorThetaHKD₈₃
  rw [thetaHKDMirror₈₀_eq_HKD₈₂]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₀ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKN₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₁₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₈_eq_HKL₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈ R R' S S' = cyclicShiftMirrorThetaHKL₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈ cyclicShiftMirrorThetaHKL₁₉ cyclicShiftMirrorThetaHKSeg₂₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈_eq_HKL₁₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈ R R' S S' = cyclicShiftMirrorThetaHKL₁₉ R R' S S' := by
  rw [thetaHKSegMirror₁₈_eq_HKL₁₉]

/-- `HKSeg₁₉` with `HKSeg₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₁₉ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₉_eq_HKL₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₉ cyclicShiftMirrorThetaHKL₂₀
  rw [thetaHKSegMirror₁₈_eq_HKL₁₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₀ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₀_eq_HKL₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₀ R R' S S' = cyclicShiftMirrorThetaHKL₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₀ cyclicShiftMirrorThetaHKL₂₁ cyclicShiftMirrorThetaHKL₁₉ cyclicShiftMirrorThetaHKSeg₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₉_eq_HKL₂₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₁ R R' S S' := by
  rw [thetaHKSegMirror₁₉_eq_HKL₂₀, thetaHKLMirror₂₀_eq_HKL₂₁]

/-- `HKF₃` with `HKSeg₁₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂x R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₃_eq_HKL₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₃ cyclicShiftMirrorThetaHKL₂₂
  rw [thetaHKSegMirror₁₉_eq_HKL₂₁_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₂ (R R' S S' : B) := (whiskerRightEquivCounit (assocCounit R R' S') S) ≪≫ ((whiskerRightEquivCounit (assocCounit R R' S') S).symm)

theorem thetaHKPairCMirror₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₂ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₄g (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₂ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₂_eq_HKF₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₂ R R' S S' = cyclicShiftMirrorThetaHKF₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₂ cyclicShiftMirrorThetaHKF₄g cyclicShiftMirrorThetaHKPair₂x cyclicShiftMirrorThetaHKL₂₁ cyclicShiftMirrorThetaHKPairC₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₄ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₂Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (Iso.refl ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₄g_eq_HKF₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄g R R' S S' = cyclicShiftMirrorThetaHKF₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₄g cyclicShiftMirrorThetaHKF₄
  rw [thetaHKPairCMirror₂_eq]

theorem thetaHKFMirror₃_eq_HKF₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₃ R R' S S' = cyclicShiftMirrorThetaHKF₄ R R' S S' := by
  rw [thetaHKFMirror₃_eq_HKL₂₂, thetaHKLMirror₂₂_eq_HKF₄g, thetaHKFMirror₄g_eq_HKF₄]

/-- `HKD₈₂` with `HKF₃` replaced by `HKF₄`. -/
def cyclicShiftMirrorThetaHKD₈₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKF₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₂_eq_HKD₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₂ R R' S S' = cyclicShiftMirrorThetaHKD₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₂ cyclicShiftMirrorThetaHKD₈₄
  rw [thetaHKFMirror₃_eq_HKF₄_d]

/-- `HKD₈₃` with `HKD₈₂` replaced by `HKD₈₄`. -/
def cyclicShiftMirrorThetaHKD₈₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₈₄ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₃_eq_HKD₈₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₃ R R' S S' = cyclicShiftMirrorThetaHKD₈₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₃ cyclicShiftMirrorThetaHKD₈₅
  rw [thetaHKDMirror₈₂_eq_HKD₈₄]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₂ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≅
      braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S') S R) ((hexS (R' ⊗ S') S R).symm) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S') S R).symm) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
