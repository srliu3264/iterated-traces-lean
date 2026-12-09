import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ed

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 34

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 3: cancel whiskerLeftEquivCounit R' (assocCounit R S S') with step 38 (right, 2 runs)
* reduction step 4: cancel (tensorLeftIso₃₃ R' (hexS S S' R)).symm with step 42 (right, 2 runs)

Continued in Region6fT26ef.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₉₃_eq_HKL₃₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₉₃ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₉₃ cyclicShiftMirrorThetaHKL₃₁₁ cyclicShiftMirrorThetaHKSeg₁₈₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₉₃_eq_HKL₃₁₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₉₃ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₁ R R' S S' := by
  rw [thetaHKSegMirror₉₃_eq_HKL₃₁₁]

/-- `HKSeg₁₇₉` with `HKSeg₉₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₃₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₇₉_eq_HKL₃₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₉ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₇₉ cyclicShiftMirrorThetaHKL₃₁₂
  rw [thetaHKSegMirror₉₃_eq_HKL₃₁₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₇₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₅ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₁₂_eq_HKL₃₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₁₂ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₁₂ cyclicShiftMirrorThetaHKL₃₁₃ cyclicShiftMirrorThetaHKL₃₁₁ cyclicShiftMirrorThetaHKSeg₁₈₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₇₉_eq_HKL₃₁₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₇₉ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₃ R R' S S' := by
  rw [thetaHKSegMirror₁₇₉_eq_HKL₃₁₂, thetaHKLMirror₃₁₂_eq_HKL₃₁₃]

/-- `HKSeg₁₈₀` with `HKSeg₁₇₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKL₃₁₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₈₀_eq_HKL₃₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₀ cyclicShiftMirrorThetaHKL₃₁₄
  rw [thetaHKSegMirror₁₇₉_eq_HKL₃₁₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₈₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₆ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₁₄_eq_HKL₃₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₁₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₁₄ cyclicShiftMirrorThetaHKL₃₁₅ cyclicShiftMirrorThetaHKL₃₁₃ cyclicShiftMirrorThetaHKSeg₁₈₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₀_eq_HKL₃₁₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₅ R R' S S' := by
  rw [thetaHKSegMirror₁₈₀_eq_HKL₃₁₄, thetaHKLMirror₃₁₄_eq_HKL₃₁₅]

/-- `HKD₂₄₅` with `HKSeg₁₈₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₀₉ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₁₅ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₃₁₀_eq_HKL₃₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₁₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₁₀ cyclicShiftMirrorThetaHKL₃₁₆
  rw [thetaHKSegMirror₁₈₀_eq_HKL₃₁₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₅₈Y (R R' S S' : B) :
    (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHKPair₅₆Y R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₈ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S S')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₈x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S')) ≪≫ whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit R S S')) _

theorem thetaHKPairMirror₅₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₈ R R' S S' = cyclicShiftMirrorThetaHKPair₅₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁₁g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (cyclicShiftMirrorThetaHKPair₅₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₆ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₁₆_eq_HKF₁₁₁g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₁₆ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₁₆ cyclicShiftMirrorThetaHKF₁₁₁g cyclicShiftMirrorThetaHKL₃₀₉ cyclicShiftMirrorThetaHKL₃₁₅ cyclicShiftMirrorThetaHKPair₅₈ cyclicShiftMirrorThetaHKPair₅₈Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₁₁₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (cyclicShiftMirrorThetaHKPair₅₈x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₆ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₁g_eq_HKF₁₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₁g R R' S S' = cyclicShiftMirrorThetaHKF₁₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₁g cyclicShiftMirrorThetaHKF₁₁₁
  rw [thetaHKPairMirror₅₈_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S')) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S) S').symm) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R' R S S') (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ((compUnit₂ (assocUnit (R' ⊗ R) S S') (assocUnit R' R (S ⊗ S'))).symm) ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R' (hexS S S' R)) (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (assocInvNat (𝟙 R') (braid S R) (𝟙 S')) ((assocInv R' R S ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso ((whiskerLeftEquivCounit R' (assocCounit R S S')).symm) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₈₄_eq_HKL₃₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₄ cyclicShiftMirrorThetaHKL₃₁₇ pentRev fullMate compCounit₂ cyclicShiftMirrorThetaHKSeg₁₈₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₄_eq_HKL₃₁₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₇ R R' S S' := by
  rw [thetaHKSegMirror₁₈₄_eq_HKL₃₁₇]

/-- `HKSeg₁₈₅` with `HKSeg₁₈₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₃₁₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₈₅_eq_HKL₃₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₅ cyclicShiftMirrorThetaHKL₃₁₈
  rw [thetaHKSegMirror₁₈₄_eq_HKL₃₁₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso ((whiskerLeftEquivCounit R' (assocCounit R S S')).symm) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₁₈_eq_HKL₃₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₁₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₁₈ cyclicShiftMirrorThetaHKL₃₁₉ cyclicShiftMirrorThetaHKL₃₁₇ cyclicShiftMirrorThetaHKSeg₁₈₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₅_eq_HKL₃₁₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₁₉ R R' S S' := by
  rw [thetaHKSegMirror₁₈₅_eq_HKL₃₁₈, thetaHKLMirror₃₁₈_eq_HKL₃₁₉]

/-- `HKSeg₁₈₆` with `HKSeg₁₈₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKL₃₁₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₈₆_eq_HKL₃₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₆ cyclicShiftMirrorThetaHKL₃₂₀
  rw [thetaHKSegMirror₁₈₅_eq_HKL₃₁₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₈₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₈₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso ((whiskerLeftEquivCounit R' (assocCounit R S S')).symm) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₂₀_eq_HKL₃₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₂₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₂₀ cyclicShiftMirrorThetaHKL₃₂₁ cyclicShiftMirrorThetaHKL₃₁₉ cyclicShiftMirrorThetaHKSeg₁₈₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₆_eq_HKL₃₂₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₁ R R' S S' := by
  rw [thetaHKSegMirror₁₈₆_eq_HKL₃₂₀, thetaHKLMirror₃₂₀_eq_HKL₃₂₁]

/-- `HKF₁₁₁` with `HKSeg₁₈₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (cyclicShiftMirrorThetaHKPair₅₈x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₂₁ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₁_eq_HKL₃₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₁ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₁ cyclicShiftMirrorThetaHKL₃₂₂
  rw [thetaHKSegMirror₁₈₆_eq_HKL₃₂₁_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₈ (R R' S S' : B) := (whiskerLeftEquivCounit R' (assocCounit R S S')) ≪≫ ((whiskerLeftEquivCounit R' (assocCounit R S S')).symm)

theorem thetaHKPairCMirror₃₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₈ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁₂g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₃₈ R R' S S') (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₂₂_eq_HKF₁₁₂g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₂₂ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₂₂ cyclicShiftMirrorThetaHKF₁₁₂g cyclicShiftMirrorThetaHKPair₅₈x cyclicShiftMirrorThetaHKL₃₂₁ cyclicShiftMirrorThetaHKPairC₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₁₁₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S'))) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₂g_eq_HKF₁₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₂g R R' S S' = cyclicShiftMirrorThetaHKF₁₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₂g cyclicShiftMirrorThetaHKF₁₁₂
  rw [thetaHKPairCMirror₃₈_eq]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅₉ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) ((tensorLeftIso₃₃ R' (hexS S S' R)).symm)) ≪≫ whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅₉x (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) ((tensorLeftIso₃₃ R' (hexS S S' R)).symm))

theorem thetaHKPairMirror₅₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅₉ R R' S S' = cyclicShiftMirrorThetaHKPair₅₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁₃g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₈₂_eq_HKF₁₁₃g (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₂ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₂ cyclicShiftMirrorThetaHKF₁₁₃g cyclicShiftMirrorThetaHKSeg₁₈₁ cyclicShiftMirrorThetaHKPair₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 4. -/
def cyclicShiftMirrorThetaHKF₁₁₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅₉x R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₃g_eq_HKF₁₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₃g R R' S S' = cyclicShiftMirrorThetaHKF₁₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₃g cyclicShiftMirrorThetaHKF₁₁₃
  rw [thetaHKPairMirror₅₉_eq]

theorem thetaHKSegMirror₁₈₂_eq_HKF₁₁₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₂ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₃ R R' S S' := by
  rw [thetaHKSegMirror₁₈₂_eq_HKF₁₁₃g, thetaHKFMirror₁₁₃g_eq_HKF₁₁₃]

/-- `HKSeg₁₈₃` with `HKSeg₁₈₂` replaced by `HKF₁₁₃`. -/
def cyclicShiftMirrorThetaHKD₂₄₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKF₁₁₃ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₈₃_eq_HKD₂₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₃ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₃ cyclicShiftMirrorThetaHKD₂₄₆
  rw [thetaHKSegMirror₁₈₂_eq_HKF₁₁₃_d]

/-- `HKF₁₁₂` with `HKSeg₁₈₃` replaced by `HKD₂₄₆`. -/
def cyclicShiftMirrorThetaHKD₂₄₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₂₄₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S'))) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₂_eq_HKD₂₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₂ R R' S S' = cyclicShiftMirrorThetaHKD₂₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₂ cyclicShiftMirrorThetaHKD₂₄₇
  rw [thetaHKSegMirror₁₈₃_eq_HKD₂₄₆]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R))) (tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)) ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

/-- `HKF₁₁₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) ((𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₁₃_eq_HKL₃₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₃ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₃ cyclicShiftMirrorThetaHKL₃₂₃ cyclicShiftMirrorThetaHKPair₅₉x cyclicShiftMirrorThetaHKSeg₁₉₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKFMirror₁₁₃_eq_HKL₃₂₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₃ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₃ R R' S S' := by
  rw [thetaHKFMirror₁₁₃_eq_HKL₃₂₃]

/-- `HKD₂₄₆` with `HKF₁₁₃` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₂₃ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₆_eq_HKL₃₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₆ cyclicShiftMirrorThetaHKL₃₂₄
  rw [thetaHKFMirror₁₁₃_eq_HKL₃₂₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (cyclicShiftMirrorThetaHKSeg₁₇₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₀ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HKD₂₄₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
