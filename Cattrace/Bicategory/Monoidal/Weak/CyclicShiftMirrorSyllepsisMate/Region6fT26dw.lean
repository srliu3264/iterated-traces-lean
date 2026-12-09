import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dv

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 26

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 31: cancel (assocCounit R (R' ⊗ S) S').symm with step 51 (right, 1 runs)
* reduction step 32: cancel (whiskerLeftEquivCounit R (assocCounit R' S S')).symm with step 50 (right, 2 runs)
* reduction step 33: exchange blocks [0,2) and [2,45) (R) to enable a cancellation

Continued in Region6fT26dx.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₄₅_eq_HKF₇₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₄₅ R R' S S' = cyclicShiftMirrorThetaHKF₇₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₄₅ cyclicShiftMirrorThetaHKF₇₄g cyclicShiftMirrorThetaHKL₂₄₄ cyclicShiftMirrorThetaHKPair₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 31. -/
def cyclicShiftMirrorThetaHKF₇₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (cyclicShiftMirrorThetaHKPair₃₈x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (compCounit₂ (assocCounit R (R' ⊗ S) S') (whiskerLeftEquivCounit R (assocCounit R' S S'))) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₄g_eq_HKF₇₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₄g R R' S S' = cyclicShiftMirrorThetaHKF₇₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₄g cyclicShiftMirrorThetaHKF₇₄
  rw [thetaHKPairMirror₃₈_eq]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₂₇ (R R' S S' : B) := ((assocCounit R (R' ⊗ S) S').symm) ≪≫ (assocCounit R (R' ⊗ S) S')

theorem thetaHKPairCMirror₂₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₂₇ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 31 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₇₅g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₂₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S S')) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₇₄_eq_HKF₇₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₄ R R' S S' = cyclicShiftMirrorThetaHKF₇₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₄ cyclicShiftMirrorThetaHKF₇₅g cyclicShiftMirrorThetaHKPair₃₈x compCounit₂ cyclicShiftMirrorThetaHKPairC₂₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 31. -/
def cyclicShiftMirrorThetaHKF₇₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S S')) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₅g_eq_HKF₇₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₅g R R' S S' = cyclicShiftMirrorThetaHKF₇₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₅g cyclicShiftMirrorThetaHKF₇₅
  rw [thetaHKPairCMirror₂₇_eq]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₃₉ (R R' S S' : B) := whiskerLeftIso _ ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₃₉x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm)

theorem thetaHKPairMirror₃₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₉ R R' S S' = cyclicShiftMirrorThetaHKPair₃₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 32 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₇₆g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKPair₃₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₄₈_eq_HKF₇₆g (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₈ R R' S S' = cyclicShiftMirrorThetaHKF₇₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₄₈ cyclicShiftMirrorThetaHKF₇₆g cyclicShiftMirrorThetaHKPair₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 32. -/
def cyclicShiftMirrorThetaHKF₇₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKPair₃₉x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₆g_eq_HKF₇₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₆g R R' S S' = cyclicShiftMirrorThetaHKF₇₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₆g cyclicShiftMirrorThetaHKF₇₆
  rw [thetaHKPairMirror₃₉_eq]

theorem thetaHKSegMirror₁₄₈_eq_HKF₇₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₈ R R' S S' = cyclicShiftMirrorThetaHKF₇₆ R R' S S' := by
  rw [thetaHKSegMirror₁₄₈_eq_HKF₇₆g, thetaHKFMirror₇₆g_eq_HKF₇₆]

/-- `HKF₇₅` with `HKSeg₁₄₈` replaced by `HKF₇₆`. -/
def cyclicShiftMirrorThetaHKD₁₇₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₇₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S S')) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₅_eq_HKD₁₇₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₅ R R' S S' = cyclicShiftMirrorThetaHKD₁₇₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₅ cyclicShiftMirrorThetaHKD₁₇₈
  rw [thetaHKSegMirror₁₄₈_eq_HKF₇₆_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₀ (R R' S S' : B) := whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₀x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm)) ≪≫ whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) _

theorem thetaHKPairMirror₄₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₀ R R' S S' = cyclicShiftMirrorThetaHKPair₄₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 32 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₇₇g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (cyclicShiftMirrorThetaHKPair₄₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S S')) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKDMirror₁₇₈_eq_HKF₇₇g (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₈ R R' S S' = cyclicShiftMirrorThetaHKF₇₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₈ cyclicShiftMirrorThetaHKF₇₇g cyclicShiftMirrorThetaHKF₇₆ cyclicShiftMirrorThetaHKPair₃₉x cyclicShiftMirrorThetaHKPair₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 32. -/
def cyclicShiftMirrorThetaHKF₇₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (cyclicShiftMirrorThetaHKPair₄₀x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S S')) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₇g_eq_HKF₇₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₇g R R' S S' = cyclicShiftMirrorThetaHKF₇₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₇g cyclicShiftMirrorThetaHKF₇₇
  rw [thetaHKPairMirror₄₀_eq]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₂₈ (R R' S S' : B) := ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) ≪≫ (whiskerLeftEquivCounit R (assocCounit R' S S'))

theorem thetaHKPairCMirror₂₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₂₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 32 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₇₈g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₂₈ R R' S S') (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₇₇_eq_HKF₇₈g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₇ R R' S S' = cyclicShiftMirrorThetaHKF₇₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₇ cyclicShiftMirrorThetaHKF₇₈g cyclicShiftMirrorThetaHKPair₄₀x cyclicShiftMirrorThetaHKPairC₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 32. -/
def cyclicShiftMirrorThetaHKF₇₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₈g_eq_HKF₇₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₈g R R' S S' = cyclicShiftMirrorThetaHKF₇₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₈g cyclicShiftMirrorThetaHKF₇₈
  rw [thetaHKPairCMirror₂₈_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₄₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S' S) (𝟙 R)) (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) (assocCounit R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₄₆ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₁₄₉ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₃_eq_HKL₂₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃ cyclicShiftMirrorThetaHKL₂₄₆ cyclicShiftMirrorThetaHKSeg₁₄₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₃_eq_HKL₂₄₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₄₆ R R' S S' := by
  rw [thetaHKSegMirror₃_eq_HKL₂₄₆]

/-- `HKSeg₄₃` with `HKSeg₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₄₇ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₄₂ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₄₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₄₃_eq_HKL₂₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₄₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₄₃ cyclicShiftMirrorThetaHKL₂₄₇
  rw [thetaHKSegMirror₃_eq_HKL₂₄₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₄₂ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₄₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₄₈ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₄₇_eq_HKL₂₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₄₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₄₇ cyclicShiftMirrorThetaHKL₂₄₈ cyclicShiftMirrorThetaHKL₂₄₆ cyclicShiftMirrorThetaHKSeg₁₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₄₃_eq_HKL₂₄₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₄₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₄₈ R R' S S' := by
  rw [thetaHKSegMirror₄₃_eq_HKL₂₄₇, thetaHKLMirror₂₄₇_eq_HKL₂₄₈]

/-- `HKSeg₁₂₄` with `HKSeg₄₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₄₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₄₀ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₄₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₂₄_eq_HKL₂₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₄ cyclicShiftMirrorThetaHKL₂₄₉
  rw [thetaHKSegMirror₄₃_eq_HKL₂₄₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₄₀ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₀ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₁₅₁ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₄₉_eq_HKL₂₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₄₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₄₉ cyclicShiftMirrorThetaHKL₂₅₀ cyclicShiftMirrorThetaHKL₂₄₈ cyclicShiftMirrorThetaHKSeg₁₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₄_eq_HKL₂₅₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₀ R R' S S' := by
  rw [thetaHKSegMirror₁₂₄_eq_HKL₂₄₉, thetaHKLMirror₂₄₉_eq_HKL₂₅₀]

/-- `HKF₆₀` with `HKSeg₁₂₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₁ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (Iso.refl (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₀_eq_HKL₂₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₀ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₀ cyclicShiftMirrorThetaHKL₂₅₁
  rw [thetaHKSegMirror₁₂₄_eq_HKL₂₅₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₁ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKF₆₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₂ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₅₁_eq_HKL₂₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₅₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₅₁ cyclicShiftMirrorThetaHKL₂₅₂ cyclicShiftMirrorThetaHKL₂₅₀ cyclicShiftMirrorThetaHKSeg₁₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₆₀_eq_HKL₂₅₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₀ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₂ R R' S S' := by
  rw [thetaHKFMirror₆₀_eq_HKL₂₅₁, thetaHKLMirror₂₅₁_eq_HKL₂₅₂]

/-- `HKD₁₇₂` with `HKF₆₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₃ (R R' S S' : B) :
    ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKL₂₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₇₂_eq_HKL₂₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₂ cyclicShiftMirrorThetaHKL₂₅₃
  rw [thetaHKFMirror₆₀_eq_HKL₂₅₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₃ (R R' S S' : B) :
    ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≅
      𝟙 ((R' ⊗ (S ⊗ S')) ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R ≪⊗≫
    Iso.refl _

/-- `HKD₁₇₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₄ (R R' S S' : B) :
    ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₅₃_eq_HKL₂₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₅₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₅₃ cyclicShiftMirrorThetaHKL₂₅₄ cyclicShiftMirrorThetaHKL₂₅₂ cyclicShiftMirrorThetaHKSeg₁₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₁₇₂_eq_HKL₂₅₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₄ R R' S S' := by
  rw [thetaHKDMirror₁₇₂_eq_HKL₂₅₃, thetaHKLMirror₂₅₃_eq_HKL₂₅₄]

/-- `HKSeg₁₄₇` with `HKD₁₇₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (cyclicShiftMirrorThetaHKL₂₅₄ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₄₇_eq_HKL₂₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₄₇ cyclicShiftMirrorThetaHKL₂₅₅
  rw [thetaHKDMirror₁₇₂_eq_HKL₂₅₄_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₁ (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S')

end BraidedMonoidalBicategory
end Cattrace
