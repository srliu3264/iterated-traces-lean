import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26dx

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 28

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* `a•`'s naturality at `(U_R, U_{R'}, b_{S',S})` read as the mate of `a`'s, so that the letter `a•_{R,R',S⊗S'}`… made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives
* reduction step 1: slide (assocUnit R R' (S ⊗ S')).symm after, then cancel; cancel (assocCounit R R' (S ⊗ S')).symm with step 30 (right, 1 runs)
* reduction step 2: exchange blocks [18,27) and [27,28) (L) to enable a cancellation

Continued in Region6fT26dz.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option linter.unusedSimpArgs false in
/-- `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)` is its mate chain `cyclicShiftMirrorThetaHKM₁`. -/
theorem thetaHKMMirror₁_nat (R R' S S' : B) :
    assocInvNat (𝟙 R) (𝟙 R') (braid S' S) = cyclicShiftMirrorThetaHKM₁ R R' S S' := by
  rw [thetaHKMMirror₁_eq_HKM₃]
  unfold cyclicShiftMirrorThetaHKM₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `assocInvNat (𝟙 R) (𝟙 R') (braid S' S)` replaced by its mate chain. -/
def cyclicShiftMirrorThetaHKN₁₉ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ((assocCounit R R' (S ⊗ S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorThetaHKM₁ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₅_eq_HKN₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₅ R R' S S' = cyclicShiftMirrorThetaHKN₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₅ cyclicShiftMirrorThetaHKN₁₉
  rw [thetaHKMMirror₁_nat R R' S S']

/-- `HKSeg₃₉` with `HKSeg₃₅` replaced by `HKN₁₉`. -/
def cyclicShiftMirrorThetaHKD₁₈₃ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKN₁₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₉_eq_HKD₁₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₉ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₉ cyclicShiftMirrorThetaHKD₁₈₃
  rw [thetaHKSegMirror₃₅_eq_HKN₁₉]

/-- `HKSeg₄₀` with `HKSeg₃₉` replaced by `HKD₁₈₃`. -/
def cyclicShiftMirrorThetaHKD₁₈₄ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₈₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₄₀_eq_HKD₁₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₄₀ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₄₀ cyclicShiftMirrorThetaHKD₁₈₄
  rw [thetaHKSegMirror₃₉_eq_HKD₁₈₃]

/-- `HKSeg₁₅₁` with `HKSeg₄₀` replaced by `HKD₁₈₄`. -/
def cyclicShiftMirrorThetaHKD₁₈₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKD₁₈₄ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₅₁_eq_HKD₁₈₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₁ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₅₁ cyclicShiftMirrorThetaHKD₁₈₅
  rw [thetaHKSegMirror₄₀_eq_HKD₁₈₄]

/-- `HKSeg₁₅₂` with `HKSeg₁₅₁` replaced by `HKD₁₈₅`. -/
def cyclicShiftMirrorThetaHKD₁₈₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₈₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₅₂_eq_HKD₁₈₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₅₂ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₅₂ cyclicShiftMirrorThetaHKD₁₈₆
  rw [thetaHKSegMirror₁₅₁_eq_HKD₁₈₅]

/-- `HKF₈₂` with `HKSeg₁₅₂` replaced by `HKD₁₈₆`. -/
def cyclicShiftMirrorThetaHKD₁₈₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₁₈₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₂_eq_HKD₁₈₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₂ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₂ cyclicShiftMirrorThetaHKD₁₈₇
  rw [thetaHKSegMirror₁₅₂_eq_HKD₁₈₆]

/-- `HKD₁₈₂` with `HKF₈₂` replaced by `HKD₁₈₇`. -/
def cyclicShiftMirrorThetaHKD₁₈₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₈₇ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₂_eq_HKD₁₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₂ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₂ cyclicShiftMirrorThetaHKD₁₈₈
  rw [thetaHKFMirror₈₂_eq_HKD₁₈₇]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S)) ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

/-- `HKM₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKMMirror₁_eq_HKL₂₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKM₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKM₁ cyclicShiftMirrorThetaHKL₂₅₆ cyclicShiftMirrorThetaHKSeg₁₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKMMirror₁_eq_HKL₂₅₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKM₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₆ R R' S S' := by
  rw [thetaHKMMirror₁_eq_HKL₂₅₆]

/-- `HKN₁₉` with `HKM₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₇ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ((assocCounit R R' (S ⊗ S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₅₆ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKNMirror₁₉_eq_HKL₂₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKN₁₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKN₁₉ cyclicShiftMirrorThetaHKL₂₅₇
  rw [thetaHKMMirror₁_eq_HKL₂₅₆_cut]

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈₉g (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ((assocCounit R R' (S ⊗ S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') (assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (whiskerRightIso ((assocUnit R R' (S ⊗ S')).symm) (assoc R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₅₇_eq_HKF₈₉g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₅₇ R R' S S' = cyclicShiftMirrorThetaHKF₈₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₅₇ cyclicShiftMirrorThetaHKF₈₉g cyclicShiftMirrorThetaHKL₂₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₈₉ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ((assocCounit R R' (S ⊗ S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') (assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (α_ (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assoc R R' (S ⊗ S')) (assocCounit R R' (S ⊗ S')) ≪≫ ρ_ (assoc R R' (S ⊗ S')) ≪≫ (λ_ (assoc R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈₉g_eq_HKF₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₉g R R' S S' = cyclicShiftMirrorThetaHKF₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₉g cyclicShiftMirrorThetaHKF₈₉
  rw [show whiskerRightIso ((assocUnit R R' (S ⊗ S')).symm) (assoc R R' (S ⊗ S')) = α_ (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assoc R R' (S ⊗ S')) (assocCounit R R' (S ⊗ S')) ≪≫ ρ_ (assoc R R' (S ⊗ S')) ≪≫ (λ_ (assoc R R' (S ⊗ S'))).symm from whiskerRightIso_unit_symm_eq_of_triangle (assocUnit R R' (S ⊗ S')) (assocCounit R R' (S ⊗ S')) (assocUnit_assocCounit_left R R' (S ⊗ S'))]

theorem thetaHKNMirror₁₉_eq_HKF₈₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHKN₁₉ R R' S S' = cyclicShiftMirrorThetaHKF₈₉ R R' S S' := by
  rw [thetaHKNMirror₁₉_eq_HKL₂₅₇, thetaHKLMirror₂₅₇_eq_HKF₈₉g, thetaHKFMirror₈₉g_eq_HKF₈₉]

/-- `HKD₁₈₃` with `HKN₁₉` replaced by `HKF₈₉`. -/
def cyclicShiftMirrorThetaHKD₁₈₉ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKF₈₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₃_eq_HKD₁₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₃ R R' S S' = cyclicShiftMirrorThetaHKD₁₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₃ cyclicShiftMirrorThetaHKD₁₈₉
  rw [thetaHKNMirror₁₉_eq_HKF₈₉_d]

/-- `HKD₁₈₄` with `HKD₁₈₃` replaced by `HKD₁₈₉`. -/
def cyclicShiftMirrorThetaHKD₁₉₀ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₈₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₄_eq_HKD₁₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₄ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₄ cyclicShiftMirrorThetaHKD₁₉₀
  rw [thetaHKDMirror₁₈₃_eq_HKD₁₈₉]

/-- `HKD₁₈₅` with `HKD₁₈₄` replaced by `HKD₁₉₀`. -/
def cyclicShiftMirrorThetaHKD₁₉₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKD₁₉₀ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₅_eq_HKD₁₉₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₅ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₅ cyclicShiftMirrorThetaHKD₁₉₁
  rw [thetaHKDMirror₁₈₄_eq_HKD₁₉₀]

/-- `HKD₁₈₆` with `HKD₁₈₅` replaced by `HKD₁₉₁`. -/
def cyclicShiftMirrorThetaHKD₁₉₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₉₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₆_eq_HKD₁₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₆ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₆ cyclicShiftMirrorThetaHKD₁₉₂
  rw [thetaHKDMirror₁₈₅_eq_HKD₁₉₁]

/-- `HKD₁₈₇` with `HKD₁₈₆` replaced by `HKD₁₉₂`. -/
def cyclicShiftMirrorThetaHKD₁₉₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₁₉₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₇_eq_HKD₁₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₇ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₇ cyclicShiftMirrorThetaHKD₁₉₃
  rw [thetaHKDMirror₁₈₆_eq_HKD₁₉₂]

/-- `HKD₁₈₈` with `HKD₁₈₇` replaced by `HKD₁₉₃`. -/
def cyclicShiftMirrorThetaHKD₁₉₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₉₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₈_eq_HKD₁₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₈ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₈ cyclicShiftMirrorThetaHKD₁₉₄
  rw [thetaHKDMirror₁₈₇_eq_HKD₁₉₃]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₅ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit R R' (S ⊗ S')).symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄₅x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit R R' (S ⊗ S')).symm)

theorem thetaHKPairMirror₄₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄₅ R R' S S' = cyclicShiftMirrorThetaHKPair₄₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉₀g (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (cyclicShiftMirrorThetaHKPair₄₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (α_ (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assoc R R' (S ⊗ S')) (assocCounit R R' (S ⊗ S')) ≪≫ ρ_ (assoc R R' (S ⊗ S')) ≪≫ (λ_ (assoc R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₈₉_eq_HKF₉₀g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₉ R R' S S' = cyclicShiftMirrorThetaHKF₉₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈₉ cyclicShiftMirrorThetaHKF₉₀g cyclicShiftMirrorThetaHKPair₄₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₉₀ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (cyclicShiftMirrorThetaHKPair₄₅x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) (α_ (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) (assoc R R' (S ⊗ S')) ≪≫ whiskerLeftIso (assoc R R' (S ⊗ S')) (assocCounit R R' (S ⊗ S')) ≪≫ ρ_ (assoc R R' (S ⊗ S')) ≪≫ (λ_ (assoc R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₀g_eq_HKF₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₀g R R' S S' = cyclicShiftMirrorThetaHKF₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₀g cyclicShiftMirrorThetaHKF₉₀
  rw [thetaHKPairMirror₄₅_eq]

theorem thetaHKFMirror₈₉_eq_HKF₉₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈₉ R R' S S' = cyclicShiftMirrorThetaHKF₉₀ R R' S S' := by
  rw [thetaHKFMirror₈₉_eq_HKF₉₀g, thetaHKFMirror₉₀g_eq_HKF₉₀]

/-- `HKD₁₈₉` with `HKF₈₉` replaced by `HKF₉₀`. -/
def cyclicShiftMirrorThetaHKD₁₉₅ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKF₉₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₈₉_eq_HKD₁₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₈₉ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₈₉ cyclicShiftMirrorThetaHKD₁₉₅
  rw [thetaHKFMirror₈₉_eq_HKF₉₀_d]

/-- `HKD₁₉₀` with `HKD₁₈₉` replaced by `HKD₁₉₅`. -/
def cyclicShiftMirrorThetaHKD₁₉₆ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₉₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₀_eq_HKD₁₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₀ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₀ cyclicShiftMirrorThetaHKD₁₉₆
  rw [thetaHKDMirror₁₈₉_eq_HKD₁₉₅]

/-- `HKD₁₉₁` with `HKD₁₉₀` replaced by `HKD₁₉₆`. -/
def cyclicShiftMirrorThetaHKD₁₉₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKD₁₉₆ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₁_eq_HKD₁₉₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₁ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₁ cyclicShiftMirrorThetaHKD₁₉₇
  rw [thetaHKDMirror₁₉₀_eq_HKD₁₉₆]

/-- `HKD₁₉₂` with `HKD₁₉₁` replaced by `HKD₁₉₇`. -/
def cyclicShiftMirrorThetaHKD₁₉₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₁₉₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₂_eq_HKD₁₉₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₂ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₂ cyclicShiftMirrorThetaHKD₁₉₈
  rw [thetaHKDMirror₁₉₁_eq_HKD₁₉₇]

/-- `HKD₁₉₃` with `HKD₁₉₂` replaced by `HKD₁₉₈`. -/
def cyclicShiftMirrorThetaHKD₁₉₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₁₉₈ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₃_eq_HKD₁₉₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₃ R R' S S' = cyclicShiftMirrorThetaHKD₁₉₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₃ cyclicShiftMirrorThetaHKD₁₉₉
  rw [thetaHKDMirror₁₉₂_eq_HKD₁₉₈]

/-- `HKD₁₉₄` with `HKD₁₉₃` replaced by `HKD₁₉₉`. -/
def cyclicShiftMirrorThetaHKD₂₀₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₉₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₄_eq_HKD₂₀₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₄ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₄ cyclicShiftMirrorThetaHKD₂₀₀
  rw [thetaHKDMirror₁₉₃_eq_HKD₁₉₉]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₂ (R R' S S' : B) := ((assocCounit R R' (S ⊗ S')).symm) ≪≫ (assocCounit R R' (S ⊗ S'))

theorem thetaHKPairCMirror₃₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉₁g (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) (cyclicShiftMirrorThetaHKPairC₃₂ R R' S S') ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₉₀_eq_HKF₉₁g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₀ R R' S S' = cyclicShiftMirrorThetaHKF₉₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₀ cyclicShiftMirrorThetaHKF₉₁g cyclicShiftMirrorThetaHKPair₄₅x cyclicShiftMirrorThetaHKPairC₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocInvNat (U_R, U_{R'}, b_{S',S})`, reduction step 1. -/
def cyclicShiftMirrorThetaHKF₉₁ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (cyclicShiftMirrorThetaHKSeg₁₅₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉₁g_eq_HKF₉₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₁g R R' S S' = cyclicShiftMirrorThetaHKF₉₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₁g cyclicShiftMirrorThetaHKF₉₁
  rw [thetaHKPairCMirror₃₂_eq]

theorem thetaHKFMirror₉₀_eq_HKF₉₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₀ R R' S S' = cyclicShiftMirrorThetaHKF₉₁ R R' S S' := by
  rw [thetaHKFMirror₉₀_eq_HKF₉₁g, thetaHKFMirror₉₁g_eq_HKF₉₁]

/-- `HKD₁₉₅` with `HKF₉₀` replaced by `HKF₉₁`. -/
def cyclicShiftMirrorThetaHKD₂₀₁ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKF₉₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₅_eq_HKD₂₀₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₅ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₅ cyclicShiftMirrorThetaHKD₂₀₁
  rw [thetaHKFMirror₉₀_eq_HKF₉₁_d]

/-- `HKD₁₉₆` with `HKD₁₉₅` replaced by `HKD₂₀₁`. -/
def cyclicShiftMirrorThetaHKD₂₀₂ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₂₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₆_eq_HKD₂₀₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₆ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₆ cyclicShiftMirrorThetaHKD₂₀₂
  rw [thetaHKDMirror₁₉₅_eq_HKD₂₀₁]

/-- `HKD₁₉₇` with `HKD₁₉₆` replaced by `HKD₂₀₂`. -/
def cyclicShiftMirrorThetaHKD₂₀₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKD₂₀₂ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₇_eq_HKD₂₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₇ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₇ cyclicShiftMirrorThetaHKD₂₀₃
  rw [thetaHKDMirror₁₉₆_eq_HKD₂₀₂]

/-- `HKD₁₉₈` with `HKD₁₉₇` replaced by `HKD₂₀₃`. -/
def cyclicShiftMirrorThetaHKD₂₀₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₀Y R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₂₀₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₈_eq_HKD₂₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₈ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₈ cyclicShiftMirrorThetaHKD₂₀₄
  rw [thetaHKDMirror₁₉₇_eq_HKD₂₀₃]

/-- `HKD₁₉₉` with `HKD₁₉₈` replaced by `HKD₂₀₄`. -/
def cyclicShiftMirrorThetaHKD₂₀₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (cyclicShiftMirrorThetaHKD₂₀₄ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R') (braid S S') (𝟙 R)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R' (syllepsis S S')) R) (braid (R' ⊗ (S ⊗ S')) R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S S' R)) (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₁₉₉_eq_HKD₂₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₁₉₉ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₁₉₉ cyclicShiftMirrorThetaHKD₂₀₅
  rw [thetaHKDMirror₁₉₈_eq_HKD₂₀₄]

/-- `HKD₂₀₀` with `HKD₁₉₉` replaced by `HKD₂₀₅`. -/
def cyclicShiftMirrorThetaHKD₂₀₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₀₅ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R R' (S ⊗ S') ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₄₄ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₀_eq_HKD₂₀₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₀ R R' S S' = cyclicShiftMirrorThetaHKD₂₀₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₀ cyclicShiftMirrorThetaHKD₂₀₆
  rw [thetaHKDMirror₁₉₉_eq_HKD₂₀₅]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≅
      (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) (whiskerRightIso ((assocInvNat (𝟙 R') (braid S' R) (𝟙 S)).symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S' S R)).symm) (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (pentRev R' R S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S)) ((whiskerRightIso (tensorIdRight (braid R' R) S' S).symm (assocInv (R ⊗ R') S' S) ≪≫ assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₆ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentRev R R' S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R R' S') S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (cyclicShiftMirrorThetaHKSeg₁₅₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₂₃_eq_HKL₂₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₃ cyclicShiftMirrorThetaHKL₂₅₈ cyclicShiftMirrorThetaHKSeg₁₅₅ cyclicShiftMirrorThetaHKSeg₁₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₃_eq_HKL₂₅₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₈ R R' S S' := by
  rw [thetaHKSegMirror₁₂₃_eq_HKL₂₅₈]

/-- `HKD₂₀₃` with `HKSeg₁₂₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₅₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKD₂₀₂ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₃_eq_HKL₂₅₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₅₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₃ cyclicShiftMirrorThetaHKL₂₅₉
  rw [thetaHKSegMirror₁₂₃_eq_HKL₂₅₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₇ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S)) ((assocNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    whiskerRightIso (hexS R' (S' ⊗ S) R) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKF₉₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₀ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₉₁_eq_HKL₂₆₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉₁ cyclicShiftMirrorThetaHKL₂₆₀ cyclicShiftMirrorThetaHKSeg₁₅₄ cyclicShiftMirrorThetaHKSeg₁₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₉₁_eq_HKL₂₆₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₀ R R' S S' := by
  rw [thetaHKFMirror₉₁_eq_HKL₂₆₀]

/-- `HKD₂₀₁` with `HKF₉₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₁ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₆₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₁_eq_HKL₂₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₁ cyclicShiftMirrorThetaHKL₂₆₁
  rw [thetaHKFMirror₉₁_eq_HKL₂₆₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₅₈ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `HKD₂₀₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₂ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₆₁_eq_HKL₂₆₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₆₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₆₁ cyclicShiftMirrorThetaHKL₂₆₂ cyclicShiftMirrorThetaHKL₂₆₀ cyclicShiftMirrorThetaHKSeg₁₅₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₂₀₁_eq_HKL₂₆₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₂ R R' S S' := by
  rw [thetaHKDMirror₂₀₁_eq_HKL₂₆₁, thetaHKLMirror₂₆₁_eq_HKL₂₆₂]

/-- `HKD₂₀₂` with `HKD₂₀₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₃ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₆₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₀₂_eq_HKL₂₆₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₀₂ cyclicShiftMirrorThetaHKL₂₆₃
  rw [thetaHKDMirror₂₀₁_eq_HKL₂₆₂_cut]

/-- `HKD₂₀₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₄ (R R' S S' : B) :
    assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₆₃_eq_HKL₂₆₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₆₃ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₆₃ cyclicShiftMirrorThetaHKL₂₆₄ cyclicShiftMirrorThetaHKL₂₆₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₂₀₂_eq_HKL₂₆₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₀₂ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₄ R R' S S' := by
  rw [thetaHKDMirror₂₀₂_eq_HKL₂₆₃, thetaHKLMirror₂₆₃_eq_HKL₂₆₄]

/-- `HKD₂₀₃` with `HKD₂₀₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assocInv R' (S' ⊗ S) R ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₅₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (cyclicShiftMirrorThetaHKL₂₆₄ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₂₅₉_eq_HKL₂₆₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₅₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₆₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₅₉ cyclicShiftMirrorThetaHKL₂₆₅
  rw [thetaHKDMirror₂₀₂_eq_HKL₂₆₄_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₄₆X (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₅₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit R' S' S) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄₆ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₄₆X R R' S S') ≪≫ whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) _

end BraidedMonoidalBicategory
end Cattrace
