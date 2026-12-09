import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26db

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 6

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 4: cancel (hexS (R' ⊗ S') S R).symm with step 20 (right, 1 runs)
* reduction step 5: cancel (assocUnit R' (S' ⊗ S) R).symm with step 50 (right, 1 runs)

Continued in Region6fT26dd.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem thetaHKSegMirror₂₅_eq_HKL₃₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₅ cyclicShiftMirrorThetaHKL₃₂
  rw [thetaHKSegMirror₂₄_eq_HKL₃₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₃ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₇ R R' S S') (assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₂_eq_HKL₃₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₂ R R' S S' = cyclicShiftMirrorThetaHKL₃₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₂ cyclicShiftMirrorThetaHKL₃₃ cyclicShiftMirrorThetaHKL₃₁ cyclicShiftMirrorThetaHKSeg₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₅_eq_HKL₃₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₅ R R' S S' = cyclicShiftMirrorThetaHKL₃₃ R R' S S' := by
  rw [thetaHKSegMirror₂₅_eq_HKL₃₂, thetaHKLMirror₃₂_eq_HKL₃₃]

/-- `HKSeg₂₆` with `HKSeg₂₅` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₄ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₃ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₂₆_eq_HKL₃₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₆ cyclicShiftMirrorThetaHKL₃₄
  rw [thetaHKSegMirror₂₅_eq_HKL₃₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₉ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₅ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₇ R R' S S') (assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₄_eq_HKL₃₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₄ cyclicShiftMirrorThetaHKL₃₅ cyclicShiftMirrorThetaHKL₃₃ cyclicShiftMirrorThetaHKSeg₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₆_eq_HKL₃₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₅ R R' S S' := by
  rw [thetaHKSegMirror₂₆_eq_HKL₃₄, thetaHKLMirror₃₄_eq_HKL₃₅]

/-- `HKF₆` with `HKSeg₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₆ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R)) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') (assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₃₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆_eq_HKL₃₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆ R R' S S' = cyclicShiftMirrorThetaHKL₃₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆ cyclicShiftMirrorThetaHKL₃₆
  rw [thetaHKSegMirror₂₆_eq_HKL₃₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₄Y (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') (assoc (R' ⊗ S') S R) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R)) (cyclicShiftMirrorThetaHKSeg₂₇ R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₄ (R R' S S' : B) := whiskerLeftIso _ ((hexS (R' ⊗ S') S R).symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₄x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') _ ≪≫ whiskerLeftIso _ ((hexS (R' ⊗ S') S R).symm)

theorem thetaHKPairMirror₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₄ R R' S S' = cyclicShiftMirrorThetaHKPair₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₇g (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₆_eq_HKF₇g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₆ R R' S S' = cyclicShiftMirrorThetaHKF₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₆ cyclicShiftMirrorThetaHKF₇g cyclicShiftMirrorThetaHKL₃₅ cyclicShiftMirrorThetaHKPair₄ cyclicShiftMirrorThetaHKPair₄Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 4. -/
def cyclicShiftMirrorThetaHKF₇ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄x R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇g_eq_HKF₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇g R R' S S' = cyclicShiftMirrorThetaHKF₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇g cyclicShiftMirrorThetaHKF₇
  rw [thetaHKPairMirror₄_eq]

theorem thetaHKFMirror₆_eq_HKF₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆ R R' S S' = cyclicShiftMirrorThetaHKF₇ R R' S S' := by
  rw [thetaHKFMirror₆_eq_HKL₃₆, thetaHKLMirror₃₆_eq_HKF₇g, thetaHKFMirror₇g_eq_HKF₇]

/-- `HKD₈₈` with `HKF₆` replaced by `HKF₇`. -/
def cyclicShiftMirrorThetaHKD₉₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKF₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₈_eq_HKD₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₈ R R' S S' = cyclicShiftMirrorThetaHKD₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₈ cyclicShiftMirrorThetaHKD₉₀
  rw [thetaHKFMirror₆_eq_HKF₇_d]

/-- `HKD₈₉` with `HKD₈₈` replaced by `HKD₉₀`. -/
def cyclicShiftMirrorThetaHKD₉₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₉₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₉_eq_HKD₉₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₉ R R' S S' = cyclicShiftMirrorThetaHKD₉₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₉ cyclicShiftMirrorThetaHKD₉₁
  rw [thetaHKDMirror₈₈_eq_HKD₉₀]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S') (braid S R) ≪≫ whiskerLeftIso (assocInv R' S' (S ⊗ R)) (tensorIdLeft R' S' (braid S R))).symm) (assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso ((pentRev R' S' R S).symm) ((braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) (whiskerRightIso (tensorRightIso₃₃ (hexS R' S' R) S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) (whiskerRightIso ((assocInvNat (𝟙 R') (braid S' R) (𝟙 S)).symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso ((tensorLeftIso₃₃ R' (hexS S' S R)).symm) (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R)) (whiskerRightIso (pentRev R' R S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ (𝟙 R' ⊗ₘ braid (S' ⊗ S) R) ≫ assocInv R' R (S' ⊗ S)) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid R' R) S' S).symm (assocInv (R ⊗ R') S' S) ≪≫ assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)) (whiskerRightIso ((hexS R' (S' ⊗ S) R).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso ((pentRev R R' S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R R' S') S) (assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (assocCounit R (R' ⊗ S') S) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R' (assocUnit S' S R)).symm) (assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (hexS (R' ⊗ S') S R) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₂₈_eq_HKL₃₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₈ cyclicShiftMirrorThetaHKL₃₇ cyclicShiftMirrorThetaHKSeg₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₈_eq_HKL₃₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₇ R R' S S' := by
  rw [thetaHKSegMirror₂₈_eq_HKL₃₇]

/-- `HKSeg₂₉` with `HKSeg₂₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₈ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₇ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₂₉_eq_HKL₃₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₉ R R' S S' = cyclicShiftMirrorThetaHKL₃₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₉ cyclicShiftMirrorThetaHKL₃₈
  rw [thetaHKSegMirror₂₈_eq_HKL₃₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₂ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₁ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (hexS (R' ⊗ S') S R) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₈_eq_HKL₃₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₈ R R' S S' = cyclicShiftMirrorThetaHKL₃₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₈ cyclicShiftMirrorThetaHKL₃₉ cyclicShiftMirrorThetaHKL₃₇ cyclicShiftMirrorThetaHKSeg₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₉_eq_HKL₃₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₉ R R' S S' = cyclicShiftMirrorThetaHKL₃₉ R R' S S' := by
  rw [thetaHKSegMirror₂₉_eq_HKL₃₈, thetaHKLMirror₃₈_eq_HKL₃₉]

/-- `HKSeg₃₀` with `HKSeg₂₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₉ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₃₀_eq_HKL₄₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₀ R R' S S' = cyclicShiftMirrorThetaHKL₄₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₃₀ cyclicShiftMirrorThetaHKL₄₀
  rw [thetaHKSegMirror₂₉_eq_HKL₃₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₃ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₃₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (hexS (R' ⊗ S') S R) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₄₀_eq_HKL₄₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₄₀ R R' S S' = cyclicShiftMirrorThetaHKL₄₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₄₀ cyclicShiftMirrorThetaHKL₄₁ cyclicShiftMirrorThetaHKL₃₉ cyclicShiftMirrorThetaHKSeg₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₃₀_eq_HKL₄₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₃₀ R R' S S' = cyclicShiftMirrorThetaHKL₄₁ R R' S S' := by
  rw [thetaHKSegMirror₃₀_eq_HKL₄₀, thetaHKLMirror₄₀_eq_HKL₄₁]

/-- `HKF₇` with `HKSeg₃₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₂ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄x R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₄₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₇_eq_HKL₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇ R R' S S' = cyclicShiftMirrorThetaHKL₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₇ cyclicShiftMirrorThetaHKL₄₂
  rw [thetaHKSegMirror₃₀_eq_HKL₄₁_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₄ (R R' S S' : B) := ((hexS (R' ⊗ S') S R).symm) ≪≫ (hexS (R' ⊗ S') S R)

theorem thetaHKPairCMirror₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₈g (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₄ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₄₂_eq_HKF₈g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₄₂ R R' S S' = cyclicShiftMirrorThetaHKF₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₄₂ cyclicShiftMirrorThetaHKF₈g cyclicShiftMirrorThetaHKPair₄x cyclicShiftMirrorThetaHKL₄₁ cyclicShiftMirrorThetaHKPairC₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 4. -/
def cyclicShiftMirrorThetaHKF₈ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₄Y R R' S S') ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (Iso.refl ((𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S))) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₈g_eq_HKF₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₈g R R' S S' = cyclicShiftMirrorThetaHKF₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₈g cyclicShiftMirrorThetaHKF₈
  rw [thetaHKPairCMirror₄_eq]

theorem thetaHKFMirror₇_eq_HKF₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₇ R R' S S' = cyclicShiftMirrorThetaHKF₈ R R' S S' := by
  rw [thetaHKFMirror₇_eq_HKL₄₂, thetaHKLMirror₄₂_eq_HKF₈g, thetaHKFMirror₈g_eq_HKF₈]

/-- `HKD₉₀` with `HKF₇` replaced by `HKF₈`. -/
def cyclicShiftMirrorThetaHKD₉₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKF₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₀_eq_HKD₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₀ R R' S S' = cyclicShiftMirrorThetaHKD₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₀ cyclicShiftMirrorThetaHKD₉₂
  rw [thetaHKFMirror₇_eq_HKF₈_d]

/-- `HKD₉₁` with `HKD₉₀` replaced by `HKD₉₂`. -/
def cyclicShiftMirrorThetaHKD₉₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₉₂ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₉₁_eq_HKD₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₉₁ R R' S S' = cyclicShiftMirrorThetaHKD₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₉₁ cyclicShiftMirrorThetaHKD₉₃
  rw [thetaHKDMirror₉₀_eq_HKD₉₂]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₃₄ (R R' S S' : B) :
    braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₅₁ R R' S S') (assoc R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `HKD₅₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₃ (R R' S S' : B) :
    braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ (braid S' S ⊗ₘ 𝟙 R)) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (R' ⊗ (S' ⊗ S)) R) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit R' S' S)) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKDMirror₅₂_eq_HKL₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₅₂ R R' S S' = cyclicShiftMirrorThetaHKL₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₅₂ cyclicShiftMirrorThetaHKL₄₃ cyclicShiftMirrorThetaHKSeg₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKDMirror₅₂_eq_HKL₄₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKD₅₂ R R' S S' = cyclicShiftMirrorThetaHKL₄₃ R R' S S' := by
  rw [thetaHKDMirror₅₂_eq_HKL₄₃]

/-- `HKD₅₃` with `HKD₅₂` cut into segments. -/
def cyclicShiftMirrorThetaHKL₄₄ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) (braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₄₃ R R' S S' ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₅₃_eq_HKL₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₅₃ R R' S S' = cyclicShiftMirrorThetaHKL₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₅₃ cyclicShiftMirrorThetaHKL₄₄
  rw [thetaHKDMirror₅₂_eq_HKL₄₃_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₅ (R R' S S' : B) := whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (braid (R' ⊗ (S' ⊗ S)) R) (whiskerLeftEquivCounit R (assocCounit R' S' S)))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₅x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (braid (R' ⊗ (S' ⊗ S)) R) (whiskerLeftEquivCounit R (assocCounit R' S' S))) ≪≫ whiskerRightIso ((assocUnit R' (S' ⊗ S) R).symm) _

theorem thetaHKPairMirror₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₅ R R' S S' = cyclicShiftMirrorThetaHKPair₅x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₉g (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₄ R R' S S' ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₄₄_eq_HKF₉g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₄₄ R R' S S' = cyclicShiftMirrorThetaHKF₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₄₄ cyclicShiftMirrorThetaHKF₉g cyclicShiftMirrorThetaHKL₄₃ cyclicShiftMirrorThetaHKPair₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 5. -/
def cyclicShiftMirrorThetaHKF₉ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₅x R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃₄ R R' S S' ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₉g_eq_HKF₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₉g R R' S S' = cyclicShiftMirrorThetaHKF₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₉g cyclicShiftMirrorThetaHKF₉
  rw [thetaHKPairMirror₅_eq]

theorem thetaHKDMirror₅₃_eq_HKF₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHKD₅₃ R R' S S' = cyclicShiftMirrorThetaHKF₉ R R' S S' := by
  rw [thetaHKDMirror₅₃_eq_HKL₄₄, thetaHKLMirror₄₄_eq_HKF₉g, thetaHKFMirror₉g_eq_HKF₉]

end BraidedMonoidalBicategory
end Cattrace
