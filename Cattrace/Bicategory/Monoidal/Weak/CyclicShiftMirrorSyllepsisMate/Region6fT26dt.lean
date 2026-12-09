import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ds

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 23

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 26: slide whiskerRightEquivUnit (assocUnit R' S R) S' before, then cancel; cancel (tensorRightIso₃₃ (hexS R' S R) S').symm with step 81 (right, 1 runs)
* reduction step 27: exchange blocks [51,80) and [80,82) (R) to enable a cancellation

Continued in Region6fT26du.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₁₉_eq_HKL₂₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₁₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₁₉ cyclicShiftMirrorThetaHKL₂₂₀ cyclicShiftMirrorThetaHKL₂₁₈ cyclicShiftMirrorThetaHKSeg₁₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPairMirror₃₁X_eq_HKL₂₂₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₁X R R' S S' = cyclicShiftMirrorThetaHKL₂₂₀ R R' S S' := by
  rw [thetaHKPairMirror₃₁X_eq_HKL₂₁₉, thetaHKLMirror₂₁₉_eq_HKL₂₂₀]

/-- `HKF₆₂` with `HKPair₃₁X` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₁₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) ((assocInv R' S R ⊗ₘ 𝟙 S'))) ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKL₂₂₀ R R' S S') ((assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₂₁₇_eq_HKL₂₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₁₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₁₇ cyclicShiftMirrorThetaHKL₂₂₁
  rw [thetaHKPairMirror₃₁X_eq_HKL₂₂₀_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₃₂Y (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≅
      (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit (R' ⊗ S) R S') ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S R) S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerRightIso (assocCounit R' (S ⊗ R) S') ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₃₂ (R R' S S' : B) := whiskerLeftIso _ ((tensorRightIso₃₃ (hexS R' S R) S').symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₃₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') _ ≪≫ whiskerLeftIso _ ((tensorRightIso₃₃ (hexS R' S R) S').symm)

theorem thetaHKPairMirror₃₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₂ R R' S S' = cyclicShiftMirrorThetaHKPair₃₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆₃g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₂₁_eq_HKF₆₃g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₂₁ R R' S S' = cyclicShiftMirrorThetaHKF₆₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₂₁ cyclicShiftMirrorThetaHKF₆₃g cyclicShiftMirrorThetaHKL₂₁₆ cyclicShiftMirrorThetaHKL₂₂₀ cyclicShiftMirrorThetaHKPair₃₂ cyclicShiftMirrorThetaHKPair₃₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26. -/
def cyclicShiftMirrorThetaHKF₆₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂x R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₃g_eq_HKF₆₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₃g R R' S S' = cyclicShiftMirrorThetaHKF₆₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₃g cyclicShiftMirrorThetaHKF₆₃
  rw [thetaHKPairMirror₃₂_eq]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₃₃ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ((tensorRightIso₃₃ (hexS R' S R) S').symm)) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₃₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ((tensorRightIso₃₃ (hexS R' S R) S').symm))

theorem thetaHKPairMirror₃₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₃ R R' S S' = cyclicShiftMirrorThetaHKPair₃₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆₄g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₃ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₆₃_eq_HKF₆₄g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₃ R R' S S' = cyclicShiftMirrorThetaHKF₆₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₃ cyclicShiftMirrorThetaHKF₆₄g cyclicShiftMirrorThetaHKPair₃₂x cyclicShiftMirrorThetaHKPair₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26. -/
def cyclicShiftMirrorThetaHKF₆₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₃x R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₄g_eq_HKF₆₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₄g R R' S S' = cyclicShiftMirrorThetaHKF₆₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₄g cyclicShiftMirrorThetaHKF₆₄
  rw [thetaHKPairMirror₃₃_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₂ (R R' S S' : B) :
    (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R R' S S') (assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S S') ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₅₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₂ (R R' S S' : B) :
    (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S') ≅
      ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexS R' S R) S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₃₂ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₅₄_eq_HKL₂₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₅₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₅₄ cyclicShiftMirrorThetaHKL₂₂₂ cyclicShiftMirrorThetaHKSeg₁₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₅₄_eq_HKL₂₂₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₅₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₂ R R' S S' := by
  rw [thetaHKSegMirror₅₄_eq_HKL₂₂₂]

/-- `HKF₆₄` with `HKSeg₅₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₃x R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKL₂₂₂ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₄_eq_HKL₂₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₄ cyclicShiftMirrorThetaHKL₂₂₃
  rw [thetaHKSegMirror₅₄_eq_HKL₂₂₂_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₂₃ (R R' S S' : B) := ((tensorRightIso₃₃ (hexS R' S R) S').symm) ≪≫ (tensorRightIso₃₃ (hexS R' S R) S')

theorem thetaHKPairCMirror₂₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₂₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆₅g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₂₃ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₃₂ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₂₃_eq_HKF₆₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₂₃ R R' S S' = cyclicShiftMirrorThetaHKF₆₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₂₃ cyclicShiftMirrorThetaHKF₆₅g cyclicShiftMirrorThetaHKPair₃₃x cyclicShiftMirrorThetaHKL₂₂₂ cyclicShiftMirrorThetaHKPairC₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 26. -/
def cyclicShiftMirrorThetaHKF₆₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (Iso.refl (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₃₂ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₅g_eq_HKF₆₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₅g R R' S S' = cyclicShiftMirrorThetaHKF₆₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₅g cyclicShiftMirrorThetaHKF₆₅
  rw [thetaHKPairCMirror₂₃_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₃ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₀₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S) S').symm) (assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₄ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≅
      (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R) (pentRev R R' S S') ≪⊗≫
    whiskerRightIso (hexS R' (S ⊗ S') R) (assocInv (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₀₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₄ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ braid (S ⊗ S') R) ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₃₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₄ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₀₈_eq_HKL₂₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₀₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₀₈ cyclicShiftMirrorThetaHKL₂₂₄ cyclicShiftMirrorThetaHKSeg₁₃₃ cyclicShiftMirrorThetaHKSeg₁₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₀₈_eq_HKL₂₂₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₀₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₄ R R' S S' := by
  rw [thetaHKSegMirror₁₀₈_eq_HKL₂₂₄]

/-- `HKSeg₁₂₈` with `HKSeg₁₀₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₅ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₂₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₉₃ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₂₈_eq_HKL₂₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₈ cyclicShiftMirrorThetaHKL₂₂₅
  rw [thetaHKSegMirror₁₀₈_eq_HKL₂₂₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S S' R)) (cyclicShiftMirrorThetaHKSeg₁₃₄ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₉₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₆ (R R' S S' : B) :
    assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₃₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₅ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₂₅_eq_HKL₂₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₂₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₂₅ cyclicShiftMirrorThetaHKL₂₂₆ cyclicShiftMirrorThetaHKL₂₂₄ cyclicShiftMirrorThetaHKSeg₁₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₈_eq_HKL₂₂₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₆ R R' S S' := by
  rw [thetaHKSegMirror₁₂₈_eq_HKL₂₂₅, thetaHKLMirror₂₂₅_eq_HKL₂₂₆]

/-- `HKSeg₁₂₉` with `HKSeg₁₂₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₂₉_eq_HKL₂₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₂₉ cyclicShiftMirrorThetaHKL₂₂₇
  rw [thetaHKSegMirror₁₂₈_eq_HKL₂₂₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₁₃₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₀₅ R R' S S') ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKD₁₇₂ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₃₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₁₃₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₅ R R' S S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₂₇_eq_HKL₂₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₂₇ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₂₇ cyclicShiftMirrorThetaHKL₂₂₈ cyclicShiftMirrorThetaHKL₂₂₆ cyclicShiftMirrorThetaHKSeg₁₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₂₉_eq_HKL₂₂₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₂₉ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₈ R R' S S' := by
  rw [thetaHKSegMirror₁₂₉_eq_HKL₂₂₇, thetaHKLMirror₂₂₇_eq_HKL₂₂₈]

/-- `HKF₆₅` with `HKSeg₁₂₉` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₂₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₂₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (Iso.refl (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₃₂ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆₅_eq_HKL₂₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆₅ R R' S S' = cyclicShiftMirrorThetaHKL₂₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆₅ cyclicShiftMirrorThetaHKL₂₂₉
  rw [thetaHKSegMirror₁₂₉_eq_HKL₂₂₈_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHKPair₃₄X (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R) ≫ assocInv R' (S ⊗ S') R ≫ braid (R' ⊗ (S ⊗ S')) R ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₃₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₂Y R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₃₄ (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₄X R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₁₃₂ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₃₄x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHKSeg₁₃₂ R R' S S') ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKPair₃₄X R R' S S') _

theorem thetaHKPairMirror₃₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃₄ R R' S S' = cyclicShiftMirrorThetaHKPair₃₄x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆₆g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKPair₃₄ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
