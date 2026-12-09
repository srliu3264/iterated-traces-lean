import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ee

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 35

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 4: cancel (tensorLeftIso₃₃ R' (hexS S S' R)).symm with step 42 (right, 2 runs)
* **stage (iv): the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ in elementary cells** — `cyclicShiftMirrorThetaHeadE₁`, `headM₃_omegaMirror_eq_E₁ : HeadM₃ ≪≫ Ωᵐ = HeadE₁`, `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₂₄_eq_HKL₃₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₂₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₂₄ cyclicShiftMirrorThetaHKL₃₂₅ cyclicShiftMirrorThetaHKL₃₂₃ cyclicShiftMirrorThetaHKSeg₁₉₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₂₄₆_eq_HKL₃₂₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₅ R R' S S' := by
  rw [thetaHKDMirror₂₄₆_eq_HKL₃₂₄, thetaHKLMirror₃₂₄_eq_HKL₃₂₅]

/-- `HKD₂₄₇` with `HKD₂₄₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₂₅ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S'))) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₂₄₇_eq_HKL₃₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₂₄₇ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₂₄₇ cyclicShiftMirrorThetaHKL₃₂₆
  rw [thetaHKDMirror₂₄₆_eq_HKL₃₂₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S') ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S) S').symm) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R' R S S') (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ((compUnit₂ (assocUnit (R' ⊗ R) S S') (assocUnit R' R (S ⊗ S'))).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R' (hexS S S' R)) (assocInv R' (R ⊗ S) S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (assocInvNat (𝟙 R') (braid S R) (𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S')) (cyclicShiftMirrorThetaHKSeg₁₉₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₃ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₈₇_eq_HKL₃₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₇ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₇ cyclicShiftMirrorThetaHKL₃₂₇ cyclicShiftMirrorThetaHKSeg₁₉₂ cyclicShiftMirrorThetaHKSeg₁₉₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₇_eq_HKL₃₂₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₇ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₇ R R' S S' := by
  rw [thetaHKSegMirror₁₈₇_eq_HKL₃₂₇]

/-- `HKSeg₁₈₈` with `HKSeg₁₈₇` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₃₂₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₈₈_eq_HKL₃₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₈ cyclicShiftMirrorThetaHKL₃₂₈
  rw [thetaHKSegMirror₁₈₇_eq_HKL₃₂₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S')) (cyclicShiftMirrorThetaHKSeg₁₉₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₄ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₂₈_eq_HKL₃₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₂₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₂₈ cyclicShiftMirrorThetaHKL₃₂₉ cyclicShiftMirrorThetaHKL₃₂₇ cyclicShiftMirrorThetaHKSeg₁₉₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₈_eq_HKL₃₂₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₂₉ R R' S S' := by
  rw [thetaHKSegMirror₁₈₈_eq_HKL₃₂₈, thetaHKLMirror₃₂₈_eq_HKL₃₂₉]

/-- `HKSeg₁₈₉` with `HKSeg₁₈₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKL₃₂₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₈₉_eq_HKL₃₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₈₉ cyclicShiftMirrorThetaHKL₃₃₀
  rw [thetaHKSegMirror₁₈₈_eq_HKL₃₂₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₉₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₈₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S')) (cyclicShiftMirrorThetaHKSeg₁₉₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₅ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₃₀_eq_HKL₃₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₃₀ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₃₀ cyclicShiftMirrorThetaHKL₃₃₁ cyclicShiftMirrorThetaHKL₃₂₉ cyclicShiftMirrorThetaHKSeg₁₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₈₉_eq_HKL₃₃₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₈₉ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₁ R R' S S' := by
  rw [thetaHKSegMirror₁₈₉_eq_HKL₃₃₀, thetaHKLMirror₃₃₀_eq_HKL₃₃₁]

/-- `HKD₂₄₇` with `HKSeg₁₈₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₂₅ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ assocInv R S S') ≫ (𝟙 R' ⊗ₘ assoc R S S'))) (assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₃₁ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₃₂₆_eq_HKL₃₃₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₂₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₂₆ cyclicShiftMirrorThetaHKL₃₃₂
  rw [thetaHKSegMirror₁₈₉_eq_HKL₃₃₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₆₀Y (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHKPair₅₈Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₂ R R' S S') (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₆₀ (R R' S S' : B) := whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₆₀Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₆₀x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKPair₆₀Y R R' S S') ≪≫ whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) _

theorem thetaHKPairMirror₆₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₆₀ R R' S S' = cyclicShiftMirrorThetaHKPair₆₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁₄g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKPair₆₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₅ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₃₂_eq_HKF₁₁₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₃₂ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₃₂ cyclicShiftMirrorThetaHKF₁₁₄g cyclicShiftMirrorThetaHKL₃₂₅ cyclicShiftMirrorThetaHKL₃₃₁ cyclicShiftMirrorThetaHKPair₆₀ cyclicShiftMirrorThetaHKPair₆₀Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 4. -/
def cyclicShiftMirrorThetaHKF₁₁₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKPair₆₀x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₅ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₄g_eq_HKF₁₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₄g R R' S S' = cyclicShiftMirrorThetaHKF₁₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₄g cyclicShiftMirrorThetaHKF₁₁₄
  rw [thetaHKPairMirror₆₀_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₉₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ R' (hexS S S' R)) (assocInv R' (R ⊗ S) S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₉₄_eq_HKL₃₃₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₉₄ cyclicShiftMirrorThetaHKL₃₃₃ cyclicShiftMirrorThetaHKSeg₁₉₃ cyclicShiftMirrorThetaHKSeg₁₉₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₉₄_eq_HKL₃₃₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₃ R R' S S' := by
  rw [thetaHKSegMirror₁₉₄_eq_HKL₃₃₃]

/-- `HKSeg₁₉₅` with `HKSeg₁₉₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKL₃₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₉₅_eq_HKL₃₃₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₉₅ cyclicShiftMirrorThetaHKL₃₃₄
  rw [thetaHKSegMirror₁₉₄_eq_HKL₃₃₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₉₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₉₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (tensorLeftIso₃₃ R' (hexS S S' R)) (assocInv R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₉₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₃₄_eq_HKL₃₃₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₃₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₃₄ cyclicShiftMirrorThetaHKL₃₃₅ cyclicShiftMirrorThetaHKL₃₃₃ cyclicShiftMirrorThetaHKSeg₁₉₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₉₅_eq_HKL₃₃₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₅ R R' S S' := by
  rw [thetaHKSegMirror₁₉₅_eq_HKL₃₃₄, thetaHKLMirror₃₃₄_eq_HKL₃₃₅]

/-- `HKF₁₁₄` with `HKSeg₁₉₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKPair₆₀x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₃₃₅ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₄_eq_HKL₃₃₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₃₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₄ cyclicShiftMirrorThetaHKL₃₃₆
  rw [thetaHKSegMirror₁₉₅_eq_HKL₃₃₅_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃₉ (R R' S S' : B) := ((tensorLeftIso₃₃ R' (hexS S S' R)).symm) ≪≫ (tensorLeftIso₃₃ R' (hexS S S' R))

theorem thetaHKPairCMirror₃₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃₉ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₁₁₅g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHKPair₆₀Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₃₉ R R' S S') (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₇ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₃₆_eq_HKF₁₁₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₃₆ R R' S S' = cyclicShiftMirrorThetaHKF₁₁₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₃₆ cyclicShiftMirrorThetaHKF₁₁₅g cyclicShiftMirrorThetaHKPair₆₀x cyclicShiftMirrorThetaHKL₃₃₅ cyclicShiftMirrorThetaHKPairC₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R', ν_{S,S'}, R)`, reduction step 4. -/
def cyclicShiftMirrorThetaHKF₁₁₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHKPair₆₀Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (Iso.refl ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')))) (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₇ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₁₁₅g_eq_HKF₁₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₅g R R' S S' = cyclicShiftMirrorThetaHKF₁₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₅g cyclicShiftMirrorThetaHKF₁₁₅
  rw [thetaHKPairCMirror₃₉_eq]

/-- **The head of the mirror Θ-half behind Frame₀ᵐ, r1ᵐ, r2ᵐ, followed by Ωᵐ, in elementary cells** (`Word₀₂ᵐ ≅ MinWordᵐ`; no block crossing is left): what `HeadM₃ ≪≫ Ωᵐ` becomes when the three slides of `R` across the block are written by BRK-A′ᵐ, YB-Rᵐ and BRK-Aᵐ and every merge `(hexS …)⁻¹` has cancelled against a split. Its cells other than units, counits and unit constraints: the pentagonators `R' S' R S`, `(R' R S' S)⁻¹`, `R R' S' S`, `R' R S S'`, `(R' S R S')⁻¹`, `R' S S' R`, `a•`'s naturalities `(assocInvNat (U, b_{S',R}, U))⁻¹`, `(assocInvNat (b_{R',R}, U, U))⁻¹`, `(assocNat (U, U, b_{S',S}))⁻¹`, `(assocInvNat (U, U, b_{S',S}))⁻¹`, `assocInvNat (b_{R',R}, U, U)`, `assocInvNat (U, b_{S,R}, U)`, `assocInvNat (U, U, b_{S',R})`, the far move `braidInterchange R' S' R S`, the Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` and the kill `whiskerLeftEquivCounit R' (whiskerRightEquivCounit (syllepsis S S') R)` of `ν_{S,S'}` in the slot `R' ⊗ (− ⊗ R)`. -/
def cyclicShiftMirrorThetaHeadE₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₁ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHKPair₆₀Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₉₇ R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₁₁₅_eq_HeadE₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₁₁₅ R R' S S' = cyclicShiftMirrorThetaHeadE₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₁₁₅ cyclicShiftMirrorThetaHeadE₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKMirror₀_eq_HeadE₁ (R R' S S' : B) : cyclicShiftMirrorThetaHK₀ R R' S S' = cyclicShiftMirrorThetaHeadE₁ R R' S S' := by
  rw [thetaHKMirror₀_eq_HKD₃, thetaHKDMirror₃_eq_HKD₆, thetaHKDMirror₆_eq_HKD₉, thetaHKDMirror₉_eq_HKD₁₂, thetaHKDMirror₁₂_eq_HKD₁₅, thetaHKDMirror₁₅_eq_HKD₁₈, thetaHKDMirror₁₈_eq_HKD₂₂, thetaHKDMirror₂₂_eq_HKD₂₆, thetaHKDMirror₂₆_eq_HKD₃₁, thetaHKDMirror₃₁_eq_HKD₃₇, thetaHKDMirror₃₇_eq_HKD₄₃, thetaHKDMirror₄₃_eq_HKD₅₀, thetaHKDMirror₅₀_eq_HKD₅₇, thetaHKDMirror₅₇_eq_HKD₆₀, thetaHKDMirror₆₀_eq_HKD₆₃, thetaHKDMirror₆₃_eq_HKD₆₇, thetaHKDMirror₆₇_eq_HKD₇₁, thetaHKDMirror₇₁_eq_HKL₆_cut, thetaHKLMirror₆_eq_HKN₁₈, thetaHKNMirror₁₈_eq_HKD₇₆, thetaHKDMirror₇₆_eq_HKD₈₁, thetaHKDMirror₈₁_eq_HKD₈₃, thetaHKDMirror₈₃_eq_HKD₈₅, thetaHKDMirror₈₅_eq_HKD₈₇, thetaHKDMirror₈₇_eq_HKD₈₉, thetaHKDMirror₈₉_eq_HKD₉₁, thetaHKDMirror₉₁_eq_HKD₉₃, thetaHKDMirror₉₃_eq_HKD₉₈, thetaHKDMirror₉₈_eq_HKD₁₀₃, thetaHKDMirror₁₀₃_eq_HKD₁₀₇, thetaHKDMirror₁₀₇_eq_HKD₁₁₁, thetaHKDMirror₁₁₁_eq_HKD₁₁₄, thetaHKDMirror₁₁₄_eq_HKD₁₁₅, thetaHKDMirror₁₁₅_eq_HKL₇₆, thetaHKLMirror₇₆_eq_HKF₁₅g, thetaHKFMirror₁₅g_eq_HKF₁₅, thetaHKFMirror₁₅_eq_HKL₇₈, thetaHKLMirror₇₈_eq_HKF₁₆g, thetaHKFMirror₁₆g_eq_HKF₁₆, thetaHKFMirror₁₆_eq_HKD₁₁₆, thetaHKDMirror₁₁₆_eq_HKD₁₁₇, thetaHKDMirror₁₁₇_eq_HKD₁₁₈, thetaHKDMirror₁₁₈_eq_HKD₁₁₉, thetaHKDMirror₁₁₉_eq_HKD₁₂₀, thetaHKDMirror₁₂₀_eq_HKD₁₂₁, thetaHKDMirror₁₂₁_eq_HKD₁₂₃, thetaHKDMirror₁₂₃_eq_HKD₁₂₄, thetaHKDMirror₁₂₄_eq_HKD₁₂₅, thetaHKDMirror₁₂₅_eq_HKD₁₂₆, thetaHKDMirror₁₂₆_eq_HKD₁₂₈, thetaHKDMirror₁₂₈_eq_HKD₁₂₉, thetaHKDMirror₁₂₉_eq_HKD₁₃₀, thetaHKDMirror₁₃₀_eq_HKD₁₃₁, thetaHKDMirror₁₃₁_eq_HKD₁₃₂, thetaHKDMirror₁₃₂_eq_HKL₁₁₆, thetaHKLMirror₁₁₆_eq_HKL₁₂₆, thetaHKLMirror₁₂₆_eq_HKF₃₂g, thetaHKFMirror₃₂g_eq_HKF₃₂, thetaHKFMirror₃₂_eq_HKL₁₃₂, thetaHKLMirror₁₃₂_eq_HKF₃₃g, thetaHKFMirror₃₃g_eq_HKF₃₃, thetaHKFMirror₃₃_eq_HKD₁₃₃, thetaHKDMirror₁₃₃_eq_HKL₁₃₃_cut, thetaHKLMirror₁₃₃_eq_HKD₁₃₄, thetaHKDMirror₁₃₄_eq_HKD₁₃₅, thetaHKDMirror₁₃₅_eq_HKD₁₃₆, thetaHKDMirror₁₃₆_eq_HKD₁₃₇, thetaHKDMirror₁₃₇_eq_HKD₁₃₈, thetaHKDMirror₁₃₈_eq_HKD₁₃₉, thetaHKDMirror₁₃₉_eq_HKD₁₄₀, thetaHKDMirror₁₄₀_eq_HKD₁₄₄, thetaHKDMirror₁₄₄_eq_HKD₁₄₉, thetaHKDMirror₁₄₉_eq_HKD₁₅₁, thetaHKDMirror₁₅₁_eq_HKD₁₅₅, thetaHKDMirror₁₅₅_eq_HKD₁₅₉, thetaHKDMirror₁₅₉_eq_HKD₁₆₁, thetaHKDMirror₁₆₁_eq_HKL₁₆₄, thetaHKLMirror₁₆₄_eq_HKL₁₇₀, thetaHKLMirror₁₇₀_eq_HKF₄₈g, thetaHKFMirror₄₈g_eq_HKF₄₈, thetaHKFMirror₄₈_eq_HKL₁₇₄, thetaHKLMirror₁₇₄_eq_HKF₄₉g, thetaHKFMirror₄₉g_eq_HKF₄₉, thetaHKFMirror₄₉_eq_HKL₁₈₀, thetaHKLMirror₁₈₀_eq_HKF₅₀g, thetaHKFMirror₅₀g_eq_HKF₅₀, thetaHKFMirror₅₀_eq_HKL₁₈₄, thetaHKLMirror₁₈₄_eq_HKF₅₁g, thetaHKFMirror₅₁g_eq_HKF₅₁, thetaHKFMirror₅₁_eq_HKL₁₈₅_cut, thetaHKLMirror₁₈₅_eq_HKD₁₆₂, thetaHKDMirror₁₆₂_eq_HKL₁₈₉, thetaHKLMirror₁₈₉_eq_HKF₅₃g, thetaHKFMirror₅₃g_eq_HKF₅₃, thetaHKFMirror₅₃_eq_HKL₁₉₁, thetaHKLMirror₁₉₁_eq_HKF₅₄g, thetaHKFMirror₅₄g_eq_HKF₅₄, thetaHKFMirror₅₄_eq_HKL₁₉₇, thetaHKLMirror₁₉₇_eq_HKF₅₅g, thetaHKFMirror₅₅g_eq_HKF₅₅, thetaHKFMirror₅₅_eq_HKL₁₉₉, thetaHKLMirror₁₉₉_eq_HKF₅₆g, thetaHKFMirror₅₆g_eq_HKF₅₆, thetaHKFMirror₅₆_eq_HKD₁₆₅, thetaHKDMirror₁₆₅_eq_HKD₁₆₈, thetaHKDMirror₁₆₈_eq_HKD₁₇₁, thetaHKDMirror₁₇₁_eq_HKD₁₇₄, thetaHKDMirror₁₇₄_eq_HKL₂₁₃, thetaHKLMirror₂₁₃_eq_HKF₆₁g, thetaHKFMirror₆₁g_eq_HKF₆₁, thetaHKFMirror₆₁_eq_HKF₆₂g, thetaHKFMirror₆₂g_eq_HKF₆₂, thetaHKFMirror₆₂_eq_HKL₂₁₇, thetaHKLMirror₂₁₇_eq_HKL₂₂₁, thetaHKLMirror₂₂₁_eq_HKF₆₃g, thetaHKFMirror₆₃g_eq_HKF₆₃, thetaHKFMirror₆₃_eq_HKF₆₄g, thetaHKFMirror₆₄g_eq_HKF₆₄, thetaHKFMirror₆₄_eq_HKL₂₂₃, thetaHKLMirror₂₂₃_eq_HKF₆₅g, thetaHKFMirror₆₅g_eq_HKF₆₅, thetaHKFMirror₆₅_eq_HKL₂₂₉, thetaHKLMirror₂₂₉_eq_HKF₆₆g, thetaHKFMirror₆₆g_eq_HKF₆₆, thetaHKFMirror₆₆_eq_HKF₆₇g, thetaHKFMirror₆₇g_eq_HKF₆₇, thetaHKFMirror₆₇_eq_HKL₂₃₀_cut, thetaHKLMirror₂₃₀_eq_HKD₁₇₅, thetaHKDMirror₁₇₅_eq_HKL₂₃₂, thetaHKLMirror₂₃₂_eq_HKL₂₃₄, thetaHKLMirror₂₃₄_eq_HKF₆₉g, thetaHKFMirror₆₉g_eq_HKF₆₉, thetaHKFMirror₆₉_eq_HKD₁₇₆, thetaHKDMirror₁₇₆_eq_HKL₂₃₅_cut, thetaHKLMirror₂₃₅_eq_HKD₁₇₇, thetaHKDMirror₁₇₇_eq_HKL₂₃₉, thetaHKLMirror₂₃₉_eq_HKL₂₄₁, thetaHKLMirror₂₄₁_eq_HKF₇₂g, thetaHKFMirror₇₂g_eq_HKF₇₂, thetaHKFMirror₇₂_eq_HKF₇₃g, thetaHKFMirror₇₃g_eq_HKF₇₃, thetaHKFMirror₇₃_eq_HKL₂₄₅, thetaHKLMirror₂₄₅_eq_HKF₇₄g, thetaHKFMirror₇₄g_eq_HKF₇₄, thetaHKFMirror₇₄_eq_HKF₇₅g, thetaHKFMirror₇₅g_eq_HKF₇₅, thetaHKFMirror₇₅_eq_HKD₁₇₈, thetaHKDMirror₁₇₈_eq_HKF₇₇g, thetaHKFMirror₇₇g_eq_HKF₇₇, thetaHKFMirror₇₇_eq_HKF₇₈g, thetaHKFMirror₇₈g_eq_HKF₇₈, thetaHKFMirror₇₈_eq_HKD₁₇₉, thetaHKDMirror₁₇₉_eq_HKD₁₈₀, thetaHKDMirror₁₈₀_eq_HKD₁₈₁, thetaHKDMirror₁₈₁_eq_HKD₁₈₂, thetaHKDMirror₁₈₂_eq_HKD₁₈₈, thetaHKDMirror₁₈₈_eq_HKD₁₉₄, thetaHKDMirror₁₉₄_eq_HKD₂₀₀, thetaHKDMirror₂₀₀_eq_HKD₂₀₆, thetaHKDMirror₂₀₆_eq_HKD₂₀₉, thetaHKDMirror₂₀₉_eq_HKD₂₁₂, thetaHKDMirror₂₁₂_eq_HKD₂₁₅, thetaHKDMirror₂₁₅_eq_HKD₂₁₈, thetaHKDMirror₂₁₈_eq_HKD₂₂₁, thetaHKDMirror₂₂₁_eq_HKD₂₂₄, thetaHKDMirror₂₂₄_eq_HKD₂₂₇, thetaHKDMirror₂₂₇_eq_HKD₂₃₀, thetaHKDMirror₂₃₀_eq_HKD₂₃₃, thetaHKDMirror₂₃₃_eq_HKD₂₃₄, thetaHKDMirror₂₃₄_eq_HKD₂₃₅, thetaHKDMirror₂₃₅_eq_HKD₂₃₇, thetaHKDMirror₂₃₇_eq_HKD₂₃₉, thetaHKDMirror₂₃₉_eq_HKD₂₄₀, thetaHKDMirror₂₄₀_eq_HKD₂₄₁, thetaHKDMirror₂₄₁_eq_HKL₂₉₄, thetaHKLMirror₂₉₄_eq_HKF₁₀₆g, thetaHKFMirror₁₀₆g_eq_HKF₁₀₆, thetaHKFMirror₁₀₆_eq_HKD₂₄₃, thetaHKDMirror₂₄₃_eq_HKL₃₀₀, thetaHKLMirror₃₀₀_eq_HKF₁₀₈g, thetaHKFMirror₁₀₈g_eq_HKF₁₀₈, thetaHKFMirror₁₀₈_eq_HKL₃₀₄, thetaHKLMirror₃₀₄_eq_HKF₁₀₉g, thetaHKFMirror₁₀₉g_eq_HKF₁₀₉, thetaHKFMirror₁₀₉_eq_HKD₂₄₅, thetaHKDMirror₂₄₅_eq_HKL₃₁₀, thetaHKLMirror₃₁₀_eq_HKL₃₁₆, thetaHKLMirror₃₁₆_eq_HKF₁₁₁g, thetaHKFMirror₁₁₁g_eq_HKF₁₁₁, thetaHKFMirror₁₁₁_eq_HKL₃₂₂, thetaHKLMirror₃₂₂_eq_HKF₁₁₂g, thetaHKFMirror₁₁₂g_eq_HKF₁₁₂, thetaHKFMirror₁₁₂_eq_HKD₂₄₇, thetaHKDMirror₂₄₇_eq_HKL₃₂₆, thetaHKLMirror₃₂₆_eq_HKL₃₃₂, thetaHKLMirror₃₃₂_eq_HKF₁₁₄g, thetaHKFMirror₁₁₄g_eq_HKF₁₁₄, thetaHKFMirror₁₁₄_eq_HKL₃₃₆, thetaHKLMirror₃₃₆_eq_HKF₁₁₅g, thetaHKFMirror₁₁₅g_eq_HKF₁₁₅, thetaHKFMirror₁₁₅_eq_HeadE₁]

/-- `HeadM₃ ≪≫ Ωᵐ` in elementary cells. -/
theorem headM₃_omegaMirror_eq_E₁ (R R' S S' : B) :
    cyclicShiftMirrorThetaHeadM₃ R R' S S' ≪≫ cyclicShiftMirrorThetaOmega R R' S S' = cyclicShiftMirrorThetaHeadE₁ R R' S S' := by
  exact (headM₃_omegaMirror_eq R R' S S').trans (thetaHKMirror₀_eq_HeadE₁ R R' S S')

/-- **Stage (iv) of the mirror Θ head**: the Θᵐ-head in elementary cells behind the frame change and r1ᵐ, r2ᵐ. -/
theorem dressing₀_headThetaMirror₁₀_omega_eq (R R' S S' : B) :
    cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMirrorThetaOmega R R' S S' =
      cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step2 R R' S S' ≪≫
        cyclicShiftMirrorThetaHeadE₁ R R' S S' := by
  rw [← Iso.trans_assoc, dressing₀_headThetaMirror₁₀_eq₃]
  simp only [Iso.trans_assoc]
  exact congrArg (fun x => cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step2 R R' S S' ≪≫ x) (headM₃_omegaMirror_eq_E₁ R R' S S')

end BraidedMonoidalBicategory
end Cattrace
