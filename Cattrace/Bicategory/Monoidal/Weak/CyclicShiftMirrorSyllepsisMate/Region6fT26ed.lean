import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ec

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 33

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 2: slide assocCounit R R' (S ⊗ S') after, then cancel; cancel (hexS R' (S ⊗ S') R).symm with step 37 (right, 2 runs)
* reduction step 3: cancel whiskerLeftEquivCounit R' (assocCounit R S S') with step 38 (right, 2 runs)

Continued in Region6fT26ee.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `HKF₁₀₆` with `HKSeg₁₇₅` replaced by `HKD₂₄₂`. -/
def cyclicShiftMirrorThetaHKD₂₄₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₄₂ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (α_ (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assocInv R R' (S ⊗ S')) ((assocUnit R R' (S ⊗ S')).symm) ≪≫ ρ_ (assocInv R R' (S ⊗ S')) ≪≫ (λ_ (assocInv R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₆_eq_HKD₂₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₆ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₆ cyclicShiftMirrorThetaHKD₂₄₃
  rw [thetaHKSegMirror₁₇₅_eq_HKD₂₄₂]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₇₆ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) ≪⊗≫
    Iso.refl _

/-- `HKF₁₀₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₇ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ((hexS R' (S ⊗ S') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₀₇_eq_HKL₂₉₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₇ cyclicShiftMirrorThetaHKL₂₉₇ cyclicShiftMirrorThetaHKPair₅₅x cyclicShiftMirrorThetaHKSeg₁₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₀₇_eq_HKL₂₉₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₇ R R' S S' := by
  rw [thetaHKFMirror₁₀₇_eq_HKL₂₉₇]

/-- `HKD₂₄₂` with `HKF₁₀₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₂₉₇ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₂_eq_HKL₂₉₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₂ cyclicShiftMirrorThetaHKL₂₉₈
  rw [thetaHKFMirror₁₀₇_eq_HKL₂₉₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₇ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKD₂₄₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso ((hexS R' (S ⊗ S') R).symm) (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₉₈_eq_HKL₂₉₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₉₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₉₈ cyclicShiftMirrorThetaHKL₂₉₉ cyclicShiftMirrorThetaHKL₂₉₇ cyclicShiftMirrorThetaHKSeg₁₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₂₄₂_eq_HKL₂₉₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₉₉ R R' S S' := by
  rw [thetaHKDMirror₂₄₂_eq_HKL₂₉₈, thetaHKLMirror₂₉₈_eq_HKL₂₉₉]

/-- `HKD₂₄₃` with `HKD₂₄₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₉₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (α_ (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assocInv R R' (S ⊗ S')) ((assocUnit R R' (S ⊗ S')).symm) ≪≫ ρ_ (assocInv R R' (S ⊗ S')) ≪≫ (λ_ (assocInv R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₃_eq_HKL₃₀₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₃ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₃ cyclicShiftMirrorThetaHKL₃₀₀
  rw [thetaHKDMirror₂₄₂_eq_HKL₂₉₉_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₅₆Y (R R' S S' : B) :
    assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    (assocCounit (R ⊗ R') S S').symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₆ (R R' S S' : B) := whiskerRightIso ((hexS R' (S ⊗ S') R).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₆x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪≫ whiskerRightIso ((hexS R' (S ⊗ S') R).symm) _

theorem thetaHKPairMirror₅₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₆ R R' S S' = cyclicShiftMirrorThetaHKPair₅₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₈g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (cyclicShiftMirrorThetaHKPair₅₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₀₀_eq_HKF₁₀₈g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₀₀ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₀₀ cyclicShiftMirrorThetaHKF₁₀₈g cyclicShiftMirrorThetaHKL₂₉₉ cyclicShiftMirrorThetaHKPair₅₆ cyclicShiftMirrorThetaHKPair₅₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₁₀₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (cyclicShiftMirrorThetaHKPair₅₆x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₈g_eq_HKF₁₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₈g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₈g cyclicShiftMirrorThetaHKF₁₀₈
  rw [thetaHKPairMirror₅₆_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₇₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₉₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₄₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (hexS R' (S ⊗ S') R) (assocInv (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₇₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₄₀_eq_HKL₃₀₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₄₀ cyclicShiftMirrorThetaHKL₃₀₁ cyclicShiftMirrorThetaHKSeg₁₇₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₄₀_eq_HKL₃₀₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₁ R R' S S' := by
  rw [thetaHKSegMirror₁₄₀_eq_HKL₃₀₁]

/-- `HKSeg₁₄₄` with `HKSeg₁₄₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKL₃₀₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₄₄_eq_HKL₃₀₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₄₄ cyclicShiftMirrorThetaHKL₃₀₂
  rw [thetaHKSegMirror₁₄₀_eq_HKL₃₀₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₇₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₄₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (hexS R' (S ⊗ S') R) (assocInv (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₀₂_eq_HKL₃₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₀₂ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₀₂ cyclicShiftMirrorThetaHKL₃₀₃ cyclicShiftMirrorThetaHKL₃₀₁ cyclicShiftMirrorThetaHKSeg₁₈₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₄₄_eq_HKL₃₀₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₃ R R' S S' := by
  rw [thetaHKSegMirror₁₄₄_eq_HKL₃₀₂, thetaHKLMirror₃₀₂_eq_HKL₃₀₃]

/-- `HKF₁₀₈` with `HKSeg₁₄₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (cyclicShiftMirrorThetaHKPair₅₆x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₀₃ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₈_eq_HKL₃₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₈ cyclicShiftMirrorThetaHKL₃₀₄
  rw [thetaHKSegMirror₁₄₄_eq_HKL₃₀₃_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₇ (R R' S S' : B) := ((hexS R' (S ⊗ S') R).symm) ≪≫ (hexS R' (S ⊗ S') R)

theorem thetaHKPairCMirror₃₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₇ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₀₉g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₃₇ R R' S S') (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₀₄_eq_HKF₁₀₉g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₀₄ R R' S S' = cyclicShiftMirrorThetaHKF₁₀₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₀₄ cyclicShiftMirrorThetaHKF₁₀₉g cyclicShiftMirrorThetaHKPair₅₆x cyclicShiftMirrorThetaHKL₃₀₃ cyclicShiftMirrorThetaHKPairC₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₁₀₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₉g_eq_HKF₁₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₉g R R' S S' = cyclicShiftMirrorThetaHKF₁₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₉g cyclicShiftMirrorThetaHKF₁₀₉
  rw [thetaHKPairCMirror₃₇_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) ((𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerLeftEquivCounit R' (assocCounit R S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₇₆_eq_HKL₃₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₆ cyclicShiftMirrorThetaHKL₃₀₅ cyclicShiftMirrorThetaHKSeg₁₈₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₇₆_eq_HKL₃₀₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₅ R R' S S' := by
  rw [thetaHKSegMirror₁₇₆_eq_HKL₃₀₅]

/-- `HKSeg₁₇₇` with `HKSeg₁₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKL₃₀₅ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₇₇_eq_HKL₃₀₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₇ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₇ cyclicShiftMirrorThetaHKL₃₀₆
  rw [thetaHKSegMirror₁₇₆_eq_HKL₃₀₅_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₇ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerLeftEquivCounit R' (assocCounit R S S'))) ≪≫ whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₇x (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerLeftEquivCounit R' (assocCounit R S S')))

theorem thetaHKPairMirror₅₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₇ R R' S S' = cyclicShiftMirrorThetaHKPair₅₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁₀g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₈₁ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKPair₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₀₆_eq_HKF₁₁₀g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₀₆ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₀₆ cyclicShiftMirrorThetaHKF₁₁₀g cyclicShiftMirrorThetaHKL₃₀₅ cyclicShiftMirrorThetaHKPair₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₁₁₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₈₁ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKPair₅₇x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₀g_eq_HKF₁₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₀g R R' S S' = cyclicShiftMirrorThetaHKF₁₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₀g cyclicShiftMirrorThetaHKF₁₁₀
  rw [thetaHKPairMirror₅₇_eq]

theorem thetaHKSegMirror₁₇₇_eq_HKF₁₁₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₇ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₀ R R' S S' := by
  rw [thetaHKSegMirror₁₇₇_eq_HKL₃₀₆, thetaHKLMirror₃₀₆_eq_HKF₁₁₀g, thetaHKFMirror₁₁₀g_eq_HKF₁₁₀]

/-- `HKSeg₁₇₈` with `HKSeg₁₇₇` replaced by `HKF₁₁₀`. -/
def cyclicShiftMirrorThetaHKD₂₄₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKF₁₁₀ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₇₈_eq_HKD₂₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₈ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₈ cyclicShiftMirrorThetaHKD₂₄₄
  rw [thetaHKSegMirror₁₇₇_eq_HKF₁₁₀_d]

/-- `HKF₁₀₉` with `HKSeg₁₇₈` replaced by `HKD₂₄₄`. -/
def cyclicShiftMirrorThetaHKD₂₄₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₄₄ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₀₉_eq_HKD₂₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₀₉ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₀₉ cyclicShiftMirrorThetaHKD₂₄₅
  rw [thetaHKSegMirror₁₇₈_eq_HKD₂₄₄]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₈₁ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

/-- `HKF₁₁₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerLeftEquivCounit R' (assocCounit R S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₁₀_eq_HKL₃₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₀ cyclicShiftMirrorThetaHKL₃₀₇ cyclicShiftMirrorThetaHKPair₅₇x cyclicShiftMirrorThetaHKSeg₁₈₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₁₀_eq_HKL₃₀₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₇ R R' S S' := by
  rw [thetaHKFMirror₁₁₀_eq_HKL₃₀₇]

/-- `HKD₂₄₄` with `HKF₁₁₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₀₇ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₄_eq_HKL₃₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₄ cyclicShiftMirrorThetaHKL₃₀₈
  rw [thetaHKFMirror₁₁₀_eq_HKL₃₀₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₂ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKD₂₄₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S S')) (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₀₈_eq_HKL₃₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₀₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₀₈ cyclicShiftMirrorThetaHKL₃₀₉ cyclicShiftMirrorThetaHKL₃₀₇ cyclicShiftMirrorThetaHKSeg₁₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₂₄₄_eq_HKL₃₀₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₀₉ R R' S S' := by
  rw [thetaHKDMirror₂₄₄_eq_HKL₃₀₈, thetaHKLMirror₃₀₈_eq_HKL₃₀₉]

/-- `HKD₂₄₅` with `HKD₂₄₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₀₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₅_eq_HKL₃₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₅ cyclicShiftMirrorThetaHKL₃₁₀
  rw [thetaHKDMirror₂₄₄_eq_HKL₃₀₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) ((pentRev R' R S S').symm) ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R' (hexS S S' R)) (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (assocInvNat (𝟙 R') (braid S R) (𝟙 S')) ((assocInv R' R S ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₉₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₄ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
