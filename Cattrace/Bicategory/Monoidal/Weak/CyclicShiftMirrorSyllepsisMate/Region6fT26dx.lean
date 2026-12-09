import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dw

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 27

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 33: exchange blocks [0,2) and [2,45) (R) to enable a cancellation
* reduction step 34: slide (assocCounit R' (S' ⊗ S) R).symm after, then cancel; cancel assocUnit R' (S' ⊗ S) R with step 45 (right, 1 runs)
* `a•`'s naturality at `(U_R, U_{R'}, b_{S',S})` read as the mate of `a`'s, so that the letter `a•_{R,R',S⊗S'}`… made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives
* reduction step 1: slide (assocCounit R R' (S ⊗ S')).symm after, then cancel; cancel assocUnit R R' (S ⊗ S') with step 4 (right, 1 runs)
* reduction step 2: slide (assocUnit R R' (S' ⊗ S)).symm before, then cancel; cancel (assocCounit R R' (S' ⊗ S)).symm with step 2 (right, 1 runs)

Continued in Region6fT26dy.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') _

theorem thetaHKPairMirror₄₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₁ R R' S S' = cyclicShiftMirrorThetaHKPair₄₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 33 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₇₉g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKPair₄₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₅₅_eq_HKF₇₉g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₅₅ R R' S S' = cyclicShiftMirrorThetaHKF₇₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₅₅ cyclicShiftMirrorThetaHKF₇₉g cyclicShiftMirrorThetaHKL₂₅₄ cyclicShiftMirrorThetaHKPair₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 33. -/
def cyclicShiftMirrorThetaHKF₇₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKPair₄₁x R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₉g_eq_HKF₇₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₉g R R' S S' = cyclicShiftMirrorThetaHKF₇₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₉g cyclicShiftMirrorThetaHKF₇₉
  rw [thetaHKPairMirror₄₁_eq]

theorem thetaHKSegMirror₁₄₇_eq_HKF₇₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₄₇ R R' S S' = cyclicShiftMirrorThetaHKF₇₉ R R' S S' := by
  rw [thetaHKSegMirror₁₄₇_eq_HKL₂₅₅, thetaHKLMirror₂₅₅_eq_HKF₇₉g, thetaHKFMirror₇₉g_eq_HKF₇₉]

/-- `HKF₇₈` with `HKSeg₁₄₇` replaced by `HKF₇₉`. -/
def cyclicShiftMirrorThetaHKD₁₇₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₇₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇₈_eq_HKD₁₇₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₈ R R' S S' = cyclicShiftMirrorThetaHKD₁₇₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₈ cyclicShiftMirrorThetaHKD₁₇₉
  rw [thetaHKSegMirror₁₄₇_eq_HKF₇₉_d]

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 34 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₀g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (whiskerRightIso (whiskerRightIso ((assocCounit R' (S' ⊗ S) R).symm) (assocInv R' (S' ⊗ S) R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₇₉_eq_HKF₈₀g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₉ R R' S S' = cyclicShiftMirrorThetaHKF₈₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇₉ cyclicShiftMirrorThetaHKF₈₀g cyclicShiftMirrorThetaHKPair₄₁x cyclicShiftMirrorThetaHKSeg₁₀₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 34. -/
def cyclicShiftMirrorThetaHKF₈₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (whiskerRightIso (λ_ (assocInv R' (S' ⊗ S) R) ≪≫ (ρ_ (assocInv R' (S' ⊗ S) R)).symm ≪≫ whiskerLeftIso (assocInv R' (S' ⊗ S) R) (assocUnit R' (S' ⊗ S) R) ≪≫ (α_ (assocInv R' (S' ⊗ S) R) (assoc R' (S' ⊗ S) R) (assocInv R' (S' ⊗ S) R)).symm) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₀g_eq_HKF₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₀g R R' S S' = cyclicShiftMirrorThetaHKF₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₀g cyclicShiftMirrorThetaHKF₈₀
  rw [show whiskerRightIso ((assocCounit R' (S' ⊗ S) R).symm) (assocInv R' (S' ⊗ S) R) = λ_ (assocInv R' (S' ⊗ S) R) ≪≫ (ρ_ (assocInv R' (S' ⊗ S) R)).symm ≪≫ whiskerLeftIso (assocInv R' (S' ⊗ S) R) (assocUnit R' (S' ⊗ S) R) ≪≫ (α_ (assocInv R' (S' ⊗ S) R) (assoc R' (S' ⊗ S) R) (assocInv R' (S' ⊗ S) R)).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit R' (S' ⊗ S) R).symm) ((assocUnit R' (S' ⊗ S) R).symm) ((by have h := (assocInvAdj R' (S' ⊗ S) R).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

theorem thetaHKFMirror₇₉_eq_HKF₈₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇₉ R R' S S' = cyclicShiftMirrorThetaHKF₈₀ R R' S S' := by
  rw [thetaHKFMirror₇₉_eq_HKF₈₀g, thetaHKFMirror₈₀g_eq_HKF₈₀]

/-- `HKD₁₇₉` with `HKF₇₉` replaced by `HKF₈₀`. -/
def cyclicShiftMirrorThetaHKD₁₈₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₈₀ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₇₉_eq_HKD₁₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₇₉ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₇₉ cyclicShiftMirrorThetaHKD₁₈₀
  rw [thetaHKFMirror₇₉_eq_HKF₈₀_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₂ (R R' S S' : B) := whiskerLeftIso _ (assocUnit R' (S' ⊗ S) R) ≪≫ whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₂x (R R' S S' : B) := whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) _ ≪≫ whiskerLeftIso _ (assocUnit R' (S' ⊗ S) R)

theorem thetaHKPairMirror₄₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₂ R R' S S' = cyclicShiftMirrorThetaHKPair₄₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 34 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₁g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₂ R R' S S') (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₀_eq_HKF₈₁g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₀ R R' S S' = cyclicShiftMirrorThetaHKF₈₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₀ cyclicShiftMirrorThetaHKF₈₁g cyclicShiftMirrorThetaHKPair₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 34. -/
def cyclicShiftMirrorThetaHKF₈₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₂x R R' S S') (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₃ R R' S S') (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₁g_eq_HKF₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₁g R R' S S' = cyclicShiftMirrorThetaHKF₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₁g cyclicShiftMirrorThetaHKF₈₁
  rw [thetaHKPairMirror₄₂_eq]

theorem thetaHKFMirror₈₀_eq_HKF₈₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₀ R R' S S' = cyclicShiftMirrorThetaHKF₈₁ R R' S S' := by
  rw [thetaHKFMirror₈₀_eq_HKF₈₁g, thetaHKFMirror₈₁g_eq_HKF₈₁]

/-- `HKD₁₈₀` with `HKF₈₀` replaced by `HKF₈₁`. -/
def cyclicShiftMirrorThetaHKD₁₈₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₈₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₀_eq_HKD₁₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₀ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₀ cyclicShiftMirrorThetaHKD₁₈₁
  rw [thetaHKFMirror₈₀_eq_HKF₈₁_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₂₉ (R R' S S' : B) := (assocUnit R' (S' ⊗ S) R) ≪≫ ((assocUnit R' (S' ⊗ S) R).symm)

theorem thetaHKPairCMirror₂₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₂₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 34 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₂g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₂₉ R R' S S') (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₁_eq_HKF₈₂g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₁ R R' S S' = cyclicShiftMirrorThetaHKF₈₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₁ cyclicShiftMirrorThetaHKF₈₂g cyclicShiftMirrorThetaHKPair₄₂x cyclicShiftMirrorThetaHKSeg₁₅₃ cyclicShiftMirrorThetaHKPairC₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 34. -/
def cyclicShiftMirrorThetaHKF₈₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₂g_eq_HKF₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₂g R R' S S' = cyclicShiftMirrorThetaHKF₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₂g cyclicShiftMirrorThetaHKF₈₂
  rw [thetaHKPairCMirror₂₉_eq]

theorem thetaHKFMirror₈₁_eq_HKF₈₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₁ R R' S S' = cyclicShiftMirrorThetaHKF₈₂ R R' S S' := by
  rw [thetaHKFMirror₈₁_eq_HKF₈₂g, thetaHKFMirror₈₂g_eq_HKF₈₂]

/-- `HKD₁₈₁` with `HKF₈₁` replaced by `HKF₈₂`. -/
def cyclicShiftMirrorThetaHKD₁₈₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKF₈₂ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₁_eq_HKD₁₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₁ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₁ cyclicShiftMirrorThetaHKD₁₈₂
  rw [thetaHKFMirror₈₁_eq_HKF₈₂_d]

/-- `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)` as the mate of `a`'s naturality: the unit of `a•_{R,R',(S' ⊗ S)}` in front, `(assocNat (𝟙 R) (𝟙 R') (braid S' S))⁻¹`, the counit of `a•_{R,R',(S ⊗ S')}` behind. -/
def cyclicShiftMirrorThetaHKM₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerRightIso ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

/-- The mate chain with `a`'s naturality as the vertical mate of `a•`'s. -/
def cyclicShiftMirrorThetaHKM₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerRightIso (vmate (assocUnit R R' (S' ⊗ S)).symm (assocCounit R R' (S ⊗ S')).symm (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

theorem thetaHKMMirror₁_eq_HKM₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKM₁ R R' S S' = cyclicShiftMirrorThetaHKM₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKM₁ cyclicShiftMirrorThetaHKM₂
  rw [assocInvNat_symm_eq_vmate_weak_mirror (braid S' S) (𝟙 R') (𝟙 R)]

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₃g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((assocCounit R R' (S ⊗ S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKMMirror₂_eq_HKF₈₃g (R R' S S' : B) : cyclicShiftMirrorThetaHKM₂ R R' S S' = cyclicShiftMirrorThetaHKF₈₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKM₂ cyclicShiftMirrorThetaHKF₈₃g vmate
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₈₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (λ_ (assocInv R R' (S ⊗ S')) ≪≫ (ρ_ (assocInv R R' (S ⊗ S'))).symm ≪≫ whiskerLeftIso (assocInv R R' (S ⊗ S')) (assocUnit R R' (S ⊗ S')) ≪≫ (α_ (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₃g_eq_HKF₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₃g R R' S S' = cyclicShiftMirrorThetaHKF₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₃g cyclicShiftMirrorThetaHKF₈₃
  rw [show whiskerRightIso ((assocCounit R R' (S ⊗ S')).symm) (assocInv R R' (S ⊗ S')) = λ_ (assocInv R R' (S ⊗ S')) ≪≫ (ρ_ (assocInv R R' (S ⊗ S'))).symm ≪≫ whiskerLeftIso (assocInv R R' (S ⊗ S')) (assocUnit R R' (S ⊗ S')) ≪≫ (α_ (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S'))).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit R R' (S ⊗ S')).symm) ((assocUnit R R' (S ⊗ S')).symm) ((by have h := (assocInvAdj R R' (S ⊗ S')).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₄₃Y (R R' S S' : B) :
    assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₃ (R R' S S' : B) := whiskerLeftIso _ (assocUnit R R' (S ⊗ S')) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₃Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₃Y R R' S S') _ ≪≫ whiskerLeftIso _ (assocUnit R R' (S ⊗ S'))

theorem thetaHKPairMirror₄₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₃ R R' S S' = cyclicShiftMirrorThetaHKPair₄₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₄g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHKPair₄₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₃_eq_HKF₈₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₃ R R' S S' = cyclicShiftMirrorThetaHKF₈₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₃ cyclicShiftMirrorThetaHKF₈₄g cyclicShiftMirrorThetaHKPair₄₃ cyclicShiftMirrorThetaHKPair₄₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₈₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHKPair₄₃x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₄g_eq_HKF₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₄g R R' S S' = cyclicShiftMirrorThetaHKF₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₄g cyclicShiftMirrorThetaHKF₈₄
  rw [thetaHKPairMirror₄₃_eq]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₀ (R R' S S' : B) := (assocUnit R R' (S ⊗ S')) ≪≫ ((assocUnit R R' (S ⊗ S')).symm)

theorem thetaHKPairCMirror₃₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₅g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (cyclicShiftMirrorThetaHKPairC₃₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₄_eq_HKF₈₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₄ R R' S S' = cyclicShiftMirrorThetaHKF₈₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₄ cyclicShiftMirrorThetaHKF₈₅g cyclicShiftMirrorThetaHKPair₄₃x cyclicShiftMirrorThetaHKPairC₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₈₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₅g_eq_HKF₈₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₅g R R' S S' = cyclicShiftMirrorThetaHKF₈₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₅g cyclicShiftMirrorThetaHKF₈₅
  rw [thetaHKPairCMirror₃₀_eq]

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₆g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S)) ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) ((assocUnit R R' (S' ⊗ S)).symm) ≪≫ ρ_ (assocInv R R' (S' ⊗ S)) ≪≫ (λ_ (assocInv R R' (S' ⊗ S))).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₅_eq_HKF₈₆g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₅ R R' S S' = cyclicShiftMirrorThetaHKF₈₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₅ cyclicShiftMirrorThetaHKF₈₆g cyclicShiftMirrorThetaHKPair₄₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₈₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₆g_eq_HKF₈₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₆g R R' S S' = cyclicShiftMirrorThetaHKF₈₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₆g cyclicShiftMirrorThetaHKF₈₆
  rw [show α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S)) ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) ((assocUnit R R' (S' ⊗ S)).symm) ≪≫ ρ_ (assocInv R R' (S' ⊗ S)) ≪≫ (λ_ (assocInv R R' (S' ⊗ S))).symm = whiskerRightIso (assocCounit R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S)) from (whiskerRightIso_unit_symm_eq_of_triangle ((assocCounit R R' (S' ⊗ S)).symm) ((assocUnit R R' (S' ⊗ S)).symm) ((by have h := (assocInvAdj R R' (S' ⊗ S)).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))).symm]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₄ (R R' S S' : B) := whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) _ ≪≫ whiskerLeftIso _ (assocInvNat (𝟙 R) (𝟙 R') (braid S' S))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₄x (R R' S S' : B) := whiskerLeftIso _ (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪≫ whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) _

theorem thetaHKPairMirror₄₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₄ R R' S S' = cyclicShiftMirrorThetaHKPair₄₄x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₇g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKPair₄₄ R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₆_eq_HKF₈₇g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₆ R R' S S' = cyclicShiftMirrorThetaHKF₈₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₆ cyclicShiftMirrorThetaHKF₈₇g cyclicShiftMirrorThetaHKPair₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₈₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKPair₄₄x R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocCounit R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₇g_eq_HKF₈₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₇g R R' S S' = cyclicShiftMirrorThetaHKF₈₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₇g cyclicShiftMirrorThetaHKF₈₇
  rw [thetaHKPairMirror₄₄_eq]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₁ (R R' S S' : B) := ((assocCounit R R' (S' ⊗ S)).symm) ≪≫ (assocCounit R R' (S' ⊗ S))

theorem thetaHKPairCMirror₃₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₈g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R) (𝟙 R') (braid S' S) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPairC₃₁ R R' S S') (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₇_eq_HKF₈₈g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₇ R R' S S' = cyclicShiftMirrorThetaHKF₈₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₇ cyclicShiftMirrorThetaHKF₈₈g cyclicShiftMirrorThetaHKPair₄₄x cyclicShiftMirrorThetaHKPairC₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₈₈ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R) (𝟙 R') (braid S' S) ≪⊗≫
    whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₈g_eq_HKF₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₈g R R' S S' = cyclicShiftMirrorThetaHKF₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₈g cyclicShiftMirrorThetaHKF₈₈
  rw [thetaHKPairCMirror₃₁_eq]

/-- The cell `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)` as a chain of one cell. -/
def cyclicShiftMirrorThetaHKM₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R) (𝟙 R') (braid S' S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₈_eq_HKM₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₈ R R' S S' = cyclicShiftMirrorThetaHKM₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₈ cyclicShiftMirrorThetaHKM₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKMMirror₁_eq_HKM₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKM₁ R R' S S' = cyclicShiftMirrorThetaHKM₃ R R' S S' := by
  rw [thetaHKMMirror₁_eq_HKM₂, thetaHKMMirror₂_eq_HKF₈₃g, thetaHKFMirror₈₃g_eq_HKF₈₃, thetaHKFMirror₈₃_eq_HKF₈₄g, thetaHKFMirror₈₄g_eq_HKF₈₄, thetaHKFMirror₈₄_eq_HKF₈₅g, thetaHKFMirror₈₅g_eq_HKF₈₅, thetaHKFMirror₈₅_eq_HKF₈₆g, thetaHKFMirror₈₆g_eq_HKF₈₆, thetaHKFMirror₈₆_eq_HKF₈₇g, thetaHKFMirror₈₇g_eq_HKF₈₇, thetaHKFMirror₈₇_eq_HKF₈₈g, thetaHKFMirror₈₈g_eq_HKF₈₈, thetaHKFMirror₈₈_eq_HKM₃]

end BraidedMonoidalBicategory
end Cattrace
