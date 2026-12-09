import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dy

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 29

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 2: exchange blocks [18,27) and [27,28) (L) to enable a cancellation
* reduction step 3: slide (assocCounit R R' (S' ⊗ S)).symm after, then cancel; cancel (hexS R' (S' ⊗ S) R).symm with step 29 (right, 1 runs)

Continued in Region6fT26ea.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₆x (R R' S S' : B) := whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₄₆X R R' S S')

theorem thetaHKPairMirror₄₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₆ R R' S S' = cyclicShiftMirrorThetaHKPair₄₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉₂g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₆₅_eq_HKF₉₂g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₆₅ R R' S S' = cyclicShiftMirrorThetaHKF₉₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₆₅ cyclicShiftMirrorThetaHKF₉₂g cyclicShiftMirrorThetaHKL₂₅₈ cyclicShiftMirrorThetaHKSeg₁₅₆ pentRev fullMate compCounit₂ cyclicShiftMirrorThetaHKL₂₆₄ cyclicShiftMirrorThetaHKPair₄₆ cyclicShiftMirrorThetaHKPair₄₆X cyclicShiftMirrorThetaHKSeg₁₅₆ pentRev fullMate compCounit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 2. -/
def cyclicShiftMirrorThetaHKF₉₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₆x R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₂g_eq_HKF₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₂g R R' S S' = cyclicShiftMirrorThetaHKF₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₂g cyclicShiftMirrorThetaHKF₉₂
  rw [thetaHKPairMirror₄₆_eq]

theorem thetaHKDMirror₂₀₃_eq_HKF₉₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₃ R R' S S' = cyclicShiftMirrorThetaHKF₉₂ R R' S S' := by
  rw [thetaHKDMirror₂₀₃_eq_HKL₂₅₉, thetaHKLMirror₂₅₉_eq_HKL₂₆₅, thetaHKLMirror₂₆₅_eq_HKF₉₂g, thetaHKFMirror₉₂g_eq_HKF₉₂]

/-- `HKD₂₀₄` with `HKD₂₀₃` replaced by `HKF₉₂`. -/
def cyclicShiftMirrorThetaHKD₂₀₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₉₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₄_eq_HKD₂₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₄ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₄ cyclicShiftMirrorThetaHKD₂₀₇
  rw [thetaHKDMirror₂₀₃_eq_HKF₉₂_d]

/-- `HKD₂₀₅` with `HKD₂₀₄` replaced by `HKD₂₀₇`. -/
def cyclicShiftMirrorThetaHKD₂₀₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₂₀₇ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₅_eq_HKD₂₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₅ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₅ cyclicShiftMirrorThetaHKD₂₀₈
  rw [thetaHKDMirror₂₀₄_eq_HKD₂₀₇]

/-- `HKD₂₀₆` with `HKD₂₀₅` replaced by `HKD₂₀₈`. -/
def cyclicShiftMirrorThetaHKD₂₀₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₀₈ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₆_eq_HKD₂₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₆ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₆ cyclicShiftMirrorThetaHKD₂₀₉
  rw [thetaHKDMirror₂₀₅_eq_HKD₂₀₈]

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉₃g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) (assocInv R R' (S' ⊗ S))) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₆X R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₉₂_eq_HKF₉₃g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₂ R R' S S' = cyclicShiftMirrorThetaHKF₉₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₂ cyclicShiftMirrorThetaHKF₉₃g cyclicShiftMirrorThetaHKPair₄₆x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₉₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (λ_ (assocInv R R' (S' ⊗ S)) ≪≫ (ρ_ (assocInv R R' (S' ⊗ S))).symm ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (assocUnit R R' (S' ⊗ S)) ≪≫ (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₆X R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₃g_eq_HKF₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₃g R R' S S' = cyclicShiftMirrorThetaHKF₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₃g cyclicShiftMirrorThetaHKF₉₃
  rw [show whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) (assocInv R R' (S' ⊗ S)) = λ_ (assocInv R R' (S' ⊗ S)) ≪≫ (ρ_ (assocInv R R' (S' ⊗ S))).symm ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (assocUnit R R' (S' ⊗ S)) ≪≫ (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit R R' (S' ⊗ S)).symm) ((assocUnit R R' (S' ⊗ S)).symm) ((by have h := (assocInvAdj R R' (S' ⊗ S)).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

theorem thetaHKFMirror₉₂_eq_HKF₉₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₂ R R' S S' = cyclicShiftMirrorThetaHKF₉₃ R R' S S' := by
  rw [thetaHKFMirror₉₂_eq_HKF₉₃g, thetaHKFMirror₉₃g_eq_HKF₉₃]

/-- `HKD₂₀₇` with `HKF₉₂` replaced by `HKF₉₃`. -/
def cyclicShiftMirrorThetaHKD₂₁₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₉₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₇_eq_HKD₂₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₇ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₇ cyclicShiftMirrorThetaHKD₂₁₀
  rw [thetaHKFMirror₉₂_eq_HKF₉₃_d]

/-- `HKD₂₀₈` with `HKD₂₀₇` replaced by `HKD₂₁₀`. -/
def cyclicShiftMirrorThetaHKD₂₁₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₂₁₀ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₈_eq_HKD₂₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₈ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₈ cyclicShiftMirrorThetaHKD₂₁₁
  rw [thetaHKDMirror₂₀₇_eq_HKD₂₁₀]

/-- `HKD₂₀₉` with `HKD₂₀₈` replaced by `HKD₂₁₁`. -/
def cyclicShiftMirrorThetaHKD₂₁₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₁₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₉_eq_HKD₂₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₉ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₉ cyclicShiftMirrorThetaHKD₂₁₂
  rw [thetaHKDMirror₂₀₈_eq_HKD₂₁₁]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≅
      (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) (whiskerRightIso ((assocInvNat (𝟙 R') (braid S' R) (𝟙 S)).symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S' S R)).symm) (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (pentRev R' R S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S)) ((whiskerRightIso (tensorIdRight (braid R' R) S' S).symm (assocInv (R ⊗ R') S' S) ≪≫ assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₅₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≅
      (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₅₅_eq_HKL₂₆₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₅₅ cyclicShiftMirrorThetaHKL₂₆₆ cyclicShiftMirrorThetaHKSeg₁₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₅₅_eq_HKL₂₆₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₆ R R' S S' := by
  rw [thetaHKSegMirror₁₅₅_eq_HKL₂₆₆]

/-- `HKF₉₃` with `HKSeg₁₅₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₆₆ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (λ_ (assocInv R R' (S' ⊗ S)) ≪≫ (ρ_ (assocInv R R' (S' ⊗ S))).symm ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (assocUnit R R' (S' ⊗ S)) ≪≫ (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₆X R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₃_eq_HKL₂₆₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₃ cyclicShiftMirrorThetaHKL₂₆₇
  rw [thetaHKSegMirror₁₅₅_eq_HKL₂₆₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₆₀ (R R' S S' : B) :
    assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      𝟙 (R ⊗ ((R' ⊗ S') ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R R' S') S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    assocCounit R (R' ⊗ S') S ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₅₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₈ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₅₆_eq_HKL₂₆₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₅₆ cyclicShiftMirrorThetaHKL₂₆₈ pentRev fullMate compCounit₂ compUnit₂ cyclicShiftMirrorThetaHKSeg₁₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₅₆_eq_HKL₂₆₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₈ R R' S S' := by
  rw [thetaHKSegMirror₁₅₆_eq_HKL₂₆₈]

/-- `HKPair₄₆X` with `HKSeg₁₅₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₉ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₂₆₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit R' S' S) ≪⊗≫
    Iso.refl _

theorem thetaHKPairMirror₄₆X_eq_HKL₂₆₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₆X R R' S S' = cyclicShiftMirrorThetaHKL₂₆₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKPair₄₆X cyclicShiftMirrorThetaHKL₂₆₉
  rw [thetaHKSegMirror₁₅₆_eq_HKL₂₆₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₆₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit R' S' S) ≪⊗≫
    Iso.refl _

/-- `HKPair₄₆X` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₇₀ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₆₉_eq_HKL₂₇₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₆₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₇₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₆₉ cyclicShiftMirrorThetaHKL₂₇₀ cyclicShiftMirrorThetaHKL₂₆₈ cyclicShiftMirrorThetaHKSeg₁₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPairMirror₄₆X_eq_HKL₂₇₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₆X R R' S S' = cyclicShiftMirrorThetaHKL₂₇₀ R R' S S' := by
  rw [thetaHKPairMirror₄₆X_eq_HKL₂₆₉, thetaHKLMirror₂₆₉_eq_HKL₂₇₀]

/-- `HKF₉₃` with `HKPair₄₆X` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₇₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₆₆ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (λ_ (assocInv R R' (S' ⊗ S)) ≪≫ (ρ_ (assocInv R R' (S' ⊗ S))).symm ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (assocUnit R R' (S' ⊗ S)) ≪≫ (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₇₀ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₂₆₇_eq_HKL₂₇₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₆₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₇₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₆₇ cyclicShiftMirrorThetaHKL₂₇₁
  rw [thetaHKPairMirror₄₆X_eq_HKL₂₇₀_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₄₇Y (R R' S S' : B) :
    𝟙 ((R ⊗ R') ⊗ (S' ⊗ S)) ≅
      assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    assocUnit R R' (S' ⊗ S) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₇ (R R' S S' : B) := whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₄₇Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₇x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₄₇Y R R' S S') ≪≫ whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) _

theorem thetaHKPairMirror₄₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₇ R R' S S' = cyclicShiftMirrorThetaHKPair₄₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉₄g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₇ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₇₁_eq_HKF₉₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₇₁ R R' S S' = cyclicShiftMirrorThetaHKF₉₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₇₁ cyclicShiftMirrorThetaHKF₉₄g cyclicShiftMirrorThetaHKL₂₆₆ cyclicShiftMirrorThetaHKL₂₇₀ cyclicShiftMirrorThetaHKPair₄₇ cyclicShiftMirrorThetaHKPair₄₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₉₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₇x R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₄g_eq_HKF₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₄g R R' S S' = cyclicShiftMirrorThetaHKF₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₄g cyclicShiftMirrorThetaHKF₉₄
  rw [thetaHKPairMirror₄₇_eq]

theorem thetaHKFMirror₉₃_eq_HKF₉₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₃ R R' S S' = cyclicShiftMirrorThetaHKF₉₄ R R' S S' := by
  rw [thetaHKFMirror₉₃_eq_HKL₂₆₇, thetaHKLMirror₂₆₇_eq_HKL₂₇₁, thetaHKLMirror₂₇₁_eq_HKF₉₄g, thetaHKFMirror₉₄g_eq_HKF₉₄]

/-- `HKD₂₁₀` with `HKF₉₃` replaced by `HKF₉₄`. -/
def cyclicShiftMirrorThetaHKD₂₁₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₉₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₁₀_eq_HKD₂₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₁₀ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₁₀ cyclicShiftMirrorThetaHKD₂₁₃
  rw [thetaHKFMirror₉₃_eq_HKF₉₄_d]

/-- `HKD₂₁₁` with `HKD₂₁₀` replaced by `HKD₂₁₃`. -/
def cyclicShiftMirrorThetaHKD₂₁₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₂₁₃ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₁₁_eq_HKD₂₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₁₁ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₁₁ cyclicShiftMirrorThetaHKD₂₁₄
  rw [thetaHKDMirror₂₁₀_eq_HKD₂₁₃]

/-- `HKD₂₁₂` with `HKD₂₁₁` replaced by `HKD₂₁₄`. -/
def cyclicShiftMirrorThetaHKD₂₁₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₁₄ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₁₂_eq_HKD₂₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₁₂ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₁₂ cyclicShiftMirrorThetaHKD₂₁₅
  rw [thetaHKDMirror₂₁₁_eq_HKD₂₁₄]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₆₂ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (cyclicShiftMirrorThetaHKSeg₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₅₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₇₂ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S)) ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₂ R R' S S') (assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₅₈_eq_HKL₂₇₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₇₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₅₈ cyclicShiftMirrorThetaHKL₂₇₂ cyclicShiftMirrorThetaHKSeg₁₅₇ cyclicShiftMirrorThetaHKSeg₁₆₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₅₈_eq_HKL₂₇₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₇₂ R R' S S' := by
  rw [thetaHKSegMirror₁₅₈_eq_HKL₂₇₂]

/-- `HKF₉₄` with `HKSeg₁₅₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₇₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₇x R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKL₂₇₂ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₄_eq_HKL₂₇₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₇₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₄ cyclicShiftMirrorThetaHKL₂₇₃
  rw [thetaHKSegMirror₁₅₈_eq_HKL₂₇₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₄₈Y (R R' S S' : B) :
    assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    (assocNat (𝟙 R) (𝟙 R') (braid S' S)).symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₈ (R R' S S' : B) := whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₄₈Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₈x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₄₈Y R R' S S') ≪≫ whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) _

theorem thetaHKPairMirror₄₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₈ R R' S S' = cyclicShiftMirrorThetaHKPair₄₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉₅g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₇Y R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKPair₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₂ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₇₃_eq_HKF₉₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₇₃ R R' S S' = cyclicShiftMirrorThetaHKF₉₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₇₃ cyclicShiftMirrorThetaHKF₉₅g cyclicShiftMirrorThetaHKPair₄₇x cyclicShiftMirrorThetaHKL₂₇₂ cyclicShiftMirrorThetaHKPair₄₈ cyclicShiftMirrorThetaHKPair₄₈Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₉₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₇Y R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKPair₄₈x R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₂ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₅g_eq_HKF₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₅g R R' S S' = cyclicShiftMirrorThetaHKF₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₅g cyclicShiftMirrorThetaHKF₉₅
  rw [thetaHKPairMirror₄₈_eq]

theorem thetaHKFMirror₉₄_eq_HKF₉₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₄ R R' S S' = cyclicShiftMirrorThetaHKF₉₅ R R' S S' := by
  rw [thetaHKFMirror₉₄_eq_HKL₂₇₃, thetaHKLMirror₂₇₃_eq_HKF₉₅g, thetaHKFMirror₉₅g_eq_HKF₉₅]

/-- `HKD₂₁₃` with `HKF₉₄` replaced by `HKF₉₅`. -/
def cyclicShiftMirrorThetaHKD₂₁₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKF₉₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₁₃_eq_HKD₂₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₁₃ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₁₃ cyclicShiftMirrorThetaHKD₂₁₆
  rw [thetaHKFMirror₉₄_eq_HKF₉₅_d]

/-- `HKD₂₁₄` with `HKD₂₁₃` replaced by `HKD₂₁₆`. -/
def cyclicShiftMirrorThetaHKD₂₁₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₂₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₁₄_eq_HKD₂₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₁₄ R R' S S' = cyclicShiftMirrorThetaHKD₂₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₁₄ cyclicShiftMirrorThetaHKD₂₁₇
  rw [thetaHKDMirror₂₁₃_eq_HKD₂₁₆]

end BraidedMonoidalBicategory
end Cattrace
