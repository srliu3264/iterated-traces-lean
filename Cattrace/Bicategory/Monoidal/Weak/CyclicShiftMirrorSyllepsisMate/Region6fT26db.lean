import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26da

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 5

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT26, hand CR's method and chain engine). Stage (iv): `cyclicShiftMirrorThetaHeadM₃` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ) followed by `cyclicShiftMirrorThetaOmega` is the chain `cyclicShiftMirrorThetaHK₀` from the mirror `Word₀₂` to the seven letters of the mirror minimal word. Its three slides of `R` across the block — `(braidNat (assoc R' S' S) (𝟙 R))⁻¹`, `(slideRWhiskerLeftFreeBreenI R S S' R')⁻¹`, `(braidNat (assocInv R' S S') (𝟙 R))⁻¹` — are written in elementary cells: BRK-A′ᵐ and BRK-Aᵐ in their frame-free forms (`braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, BrickSlideRAssocFree) and YB-Rᵐ (`whiskerNatLeft_braidNatFstViaBreenR_eq`, BrickYangBaxterTransportR, with `tensorLeftIso₆₆_symm`). Then the merges of the head and of the slides cancel against the splits of the next slide or of Ωᵐ: inverse pairs are brought together by exchanges of cells on disjoint letters and by the triangle identities; two places need a choice the reducer does not make by itself — `assocInvNat (U_R, U_{R'}, b_{S',S})` is read as the mate of `a`'s naturality (so that the letter made by the merge `(hexS R' (S' ⊗ S) R)⁻¹` survives), and SL-mid in its `a•` form at `(R', ν_{S,S'}, R)` is read backwards (the head's kill of `ν_{S,S'}` moves to the slot `R' ⊗ (− ⊗ R)`, in front of `a•_{R',S⊗S',R}`; `whiskerEquivCounit_mid_assocInv_iso_eq`, BrickKillSlotMidAssocInvIso, the iso form of LA2's `whiskerEquivCounit_mid_assocInv_eq`). Result: `cyclicShiftMirrorThetaHeadE₁` with `dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁`. Every step is a named equation between explicit chains, written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh3.py`).

This module:
* reduction step 3: cancel (assocUnit (R' ⊗ S') S R).symm with step 16 (left, 1 runs)
* reduction step 4: cancel (hexS (R' ⊗ S') S R).symm with step 20 (right, 1 runs)

Continued in Region6fT26dc.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₃ (R R' S S' : B) :
    𝟙 (((R' ⊗ S') ⊗ S) ⊗ R) ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightEquivUnit (assocUnit R' S' S) R ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit R' (S' ⊗ S) R) ((assocInv R' S' S ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R) (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit S' S R)) (assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- `HKPair₂Y` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₃ (R R' S S' : B) :
    assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (braid (R' ⊗ S') R ⊗ₘ 𝟙 S) ≅
      (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPairMirror₂Y_eq_HKL₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂Y R R' S S' = cyclicShiftMirrorThetaHKL₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKPair₂Y cyclicShiftMirrorThetaHKL₂₃ cyclicShiftMirrorThetaHKSeg₂₂ cyclicShiftMirrorThetaHKSeg₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPairMirror₂Y_eq_HKL₂₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂Y R R' S S' = cyclicShiftMirrorThetaHKL₂₃ R R' S S' := by
  rw [thetaHKPairMirror₂Y_eq_HKL₂₃]

/-- `HKF₄` with `HKPair₂Y` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₄ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₃ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (Iso.refl ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₄_eq_HKL₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄ R R' S S' = cyclicShiftMirrorThetaHKL₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₄ cyclicShiftMirrorThetaHKL₂₄
  rw [thetaHKPairMirror₂Y_eq_HKL₂₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso (assocUnit R' S' (S ⊗ R)) (assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator R' S' S R).symm) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S' S) R) (compCounit₂ (assocCounit R' (S' ⊗ S) R) (whiskerLeftEquivCounit R' (assocCounit S' S R)))) (assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (hexS (R' ⊗ S') S R) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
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

/-- `HKN₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (R' ⊗ S') S R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKNMirror₈_eq_HKL₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKN₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKN₈ cyclicShiftMirrorThetaHKL₂₅ slideRAssocInvHexS pentRev fullMate compUnit₂ cyclicShiftMirrorThetaHKSeg₂₄ pentRev fullMate compUnit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKNMirror₈_eq_HKL₂₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKN₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₅ R R' S S' := by
  rw [thetaHKNMirror₈_eq_HKL₂₅]

/-- `HKSeg₂₀` with `HKN₈` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₆ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₅ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₂₀_eq_HKL₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₀ R R' S S' = cyclicShiftMirrorThetaHKL₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₀ cyclicShiftMirrorThetaHKL₂₆
  rw [thetaHKNMirror₈_eq_HKL₂₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₅ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₄ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₇ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (R' ⊗ S') S R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₆_eq_HKL₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₆ R R' S S' = cyclicShiftMirrorThetaHKL₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₆ cyclicShiftMirrorThetaHKL₂₇ cyclicShiftMirrorThetaHKL₂₅ cyclicShiftMirrorThetaHKSeg₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₀_eq_HKL₂₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₀ R R' S S' = cyclicShiftMirrorThetaHKL₂₇ R R' S S' := by
  rw [thetaHKSegMirror₂₀_eq_HKL₂₆, thetaHKLMirror₂₆_eq_HKL₂₇]

/-- `HKSeg₂₁` with `HKSeg₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₈ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₇ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₂₁_eq_HKL₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₁ cyclicShiftMirrorThetaHKL₂₈
  rw [thetaHKSegMirror₂₀_eq_HKL₂₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₆ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₅ R R' S S') ((𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftMirrorThetaHKD₆₈ R R' S S') ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' S S') R).symm) (braid ((R' ⊗ S) ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₂₉ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (R' ⊗ S') S R) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₂₈_eq_HKL₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₈ R R' S S' = cyclicShiftMirrorThetaHKL₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₈ cyclicShiftMirrorThetaHKL₂₉ cyclicShiftMirrorThetaHKL₂₇ cyclicShiftMirrorThetaHKSeg₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₁_eq_HKL₂₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₁ R R' S S' = cyclicShiftMirrorThetaHKL₂₉ R R' S S' := by
  rw [thetaHKSegMirror₂₁_eq_HKL₂₈, thetaHKLMirror₂₈_eq_HKL₂₉]

/-- `HKF₄` with `HKSeg₂₁` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKL₂₃ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (Iso.refl ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKL₂₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKLMirror₂₄_eq_HKL₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHKL₂₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₂₄ cyclicShiftMirrorThetaHKL₃₀
  rw [thetaHKSegMirror₂₁_eq_HKL₂₉_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHKPair₃ (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') _ ≪≫ whiskerLeftIso _ (assocUnit (R' ⊗ S') S R)

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHKPair₃x (R R' S S' : B) := whiskerLeftIso _ (assocUnit (R' ⊗ S') S R) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') _

theorem thetaHKPairMirror₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₃ R R' S S' = cyclicShiftMirrorThetaHKPair₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₅g (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₂ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃ R R' S S') (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKLMirror₃₀_eq_HKF₅g (R R' S S' : B) : cyclicShiftMirrorThetaHKL₃₀ R R' S S' = cyclicShiftMirrorThetaHKF₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKL₃₀ cyclicShiftMirrorThetaHKF₅g cyclicShiftMirrorThetaHKL₂₃ cyclicShiftMirrorThetaHKL₂₉ cyclicShiftMirrorThetaHKPair₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₅ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₂ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPair₃x R R' S S') (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₅g_eq_HKF₅ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₅g R R' S S' = cyclicShiftMirrorThetaHKF₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₅g cyclicShiftMirrorThetaHKF₅
  rw [thetaHKPairMirror₃_eq]

theorem thetaHKFMirror₄_eq_HKF₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₄ R R' S S' = cyclicShiftMirrorThetaHKF₅ R R' S S' := by
  rw [thetaHKFMirror₄_eq_HKL₂₄, thetaHKLMirror₂₄_eq_HKL₃₀, thetaHKLMirror₃₀_eq_HKF₅g, thetaHKFMirror₅g_eq_HKF₅]

/-- `HKD₈₄` with `HKF₄` replaced by `HKF₅`. -/
def cyclicShiftMirrorThetaHKD₈₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKF₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₄_eq_HKD₈₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₄ R R' S S' = cyclicShiftMirrorThetaHKD₈₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₄ cyclicShiftMirrorThetaHKD₈₆
  rw [thetaHKFMirror₄_eq_HKF₅_d]

/-- `HKD₈₅` with `HKD₈₄` replaced by `HKD₈₆`. -/
def cyclicShiftMirrorThetaHKD₈₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₈₆ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₅_eq_HKD₈₇ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₅ R R' S S' = cyclicShiftMirrorThetaHKD₈₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₅ cyclicShiftMirrorThetaHKD₈₇
  rw [thetaHKDMirror₈₄_eq_HKD₈₆]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHKPairC₃ (R R' S S' : B) := ((assocUnit (R' ⊗ S') S R).symm) ≪≫ (assocUnit (R' ⊗ S') S R)

theorem thetaHKPairCMirror₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHKPairC₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHKF₆g (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKPairC₃ R R' S S') (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') (assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKFMirror₅_eq_HKF₆g (R R' S S' : B) : cyclicShiftMirrorThetaHKF₅ R R' S S' = cyclicShiftMirrorThetaHKF₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₅ cyclicShiftMirrorThetaHKF₆g cyclicShiftMirrorThetaHKSeg₂₂ cyclicShiftMirrorThetaHKPair₃x cyclicShiftMirrorThetaHKPairC₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ωᵐ, reduction step 3. -/
def cyclicShiftMirrorThetaHKF₆ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      braid ((R' ⊗ S) ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ (𝟙 (R' ⊗ S') ⊗ₘ braid S R) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (whiskerRightIso ((hexS (R' ⊗ S') S R).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R)) (braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S S') ⊗ₘ 𝟙 R) ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₃ R R' S S') (assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKFMirror₆g_eq_HKF₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKF₆g R R' S S' = cyclicShiftMirrorThetaHKF₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKF₆g cyclicShiftMirrorThetaHKF₆
  rw [thetaHKPairCMirror₃_eq]

theorem thetaHKFMirror₅_eq_HKF₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHKF₅ R R' S S' = cyclicShiftMirrorThetaHKF₆ R R' S S' := by
  rw [thetaHKFMirror₅_eq_HKF₆g, thetaHKFMirror₆g_eq_HKF₆]

/-- `HKD₈₆` with `HKF₅` replaced by `HKF₆`. -/
def cyclicShiftMirrorThetaHKD₈₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftMirrorThetaHJSeg₉₄ R R' S S') (assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHKF₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R) ((assocCounit R (R' ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₆_eq_HKD₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₆ R R' S S' = cyclicShiftMirrorThetaHKD₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₆ cyclicShiftMirrorThetaHKD₈₈
  rw [thetaHKFMirror₅_eq_HKF₆_d]

/-- `HKD₈₇` with `HKD₈₆` replaced by `HKD₈₈`. -/
def cyclicShiftMirrorThetaHKD₈₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S S')).symm) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKD₈₈ R R' S S') ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' S R) S') ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHKSeg₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKDMirror₈₇_eq_HKD₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHKD₈₇ R R' S S' = cyclicShiftMirrorThetaHKD₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKD₈₇ cyclicShiftMirrorThetaHKD₈₉
  rw [thetaHKDMirror₈₆_eq_HKD₈₈]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≅
      assocInv R' S' (S ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R) (assocUnit R' S' (S ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator R' S' S R).symm) (assocInv R' S' (S ⊗ R))) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S' S) R) (compCounit₂ (assocCounit R' (S' ⊗ S) R) (whiskerLeftEquivCounit R' (assocCounit S' S R)))) (assocInv R' S' (S ⊗ R)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHKSeg₂₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R) ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R) ≫ assocInv R' S' (S ⊗ R)) (whiskerRightIso (hexS (R' ⊗ S') S R) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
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

/-- `HKSeg₂₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≅
      assocInv R' (S' ⊗ S) R ≫ braid (R' ⊗ (S' ⊗ S)) R ≫ (𝟙 R ⊗ₘ assocInv R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S' S R)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₂₇ R R' S S') (assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S)) ≪⊗≫
    cyclicShiftMirrorThetaHKSeg₂₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₂₄_eq_HKL₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₂₄ cyclicShiftMirrorThetaHKL₃₁ cyclicShiftMirrorThetaHKSeg₂₇ cyclicShiftMirrorThetaHKSeg₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₂₄_eq_HKL₃₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₂₄ R R' S S' = cyclicShiftMirrorThetaHKL₃₁ R R' S S' := by
  rw [thetaHKSegMirror₂₄_eq_HKL₃₁]

/-- `HKSeg₂₅` with `HKSeg₂₄` cut into segments. -/
def cyclicShiftMirrorThetaHKL₃₂ (R R' S S' : B) :
    assoc R' (S' ⊗ S) R ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ assocInv S' S R) ≫ assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S') S R ≫ assocInv (R' ⊗ S') S R ≫ braid ((R' ⊗ S') ⊗ S) R ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≅
      ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ braid (R' ⊗ (S ⊗ S')) R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' (S' ⊗ S) R) (whiskerRightIso (cyclicShiftMirrorThetaHKL₃₁ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)))) ≪⊗≫
    cyclicShiftMirrorThetaHKD₅₃ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
