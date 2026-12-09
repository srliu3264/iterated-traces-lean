import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fc

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 24

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 7: cancel (assocUnit R R' (S' ⊗ S)).symm with step 31 (right, 1 runs)
* reduction step 8: cancel assocInvNat (𝟙 R) (𝟙 R') (braid S' S) with step 30 (right, 1 runs)
* reduction step 9: cancel (braidInterchange R' S R S').symm with step 31 (right, 1 runs)

Continued in Region6fT26fe.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₇₉_eq_HLL₂₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₉ cyclicShiftMirrorThetaHLL₂₂₀ cyclicShiftMirrorThetaHLPair₃₈x cyclicShiftMirrorThetaHLSeg₁₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₇₉_eq_HLL₂₂₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₀ R R' S S' := by
  rw [thetaHLFMirror₇₉_eq_HLL₂₂₀]

/-- `HLD₁₂₆` with `HLF₇₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₂₂₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (Iso.refl (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₆_eq_HLL₂₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₆ cyclicShiftMirrorThetaHLL₂₂₁
  rw [thetaHLFMirror₇₉_eq_HLL₂₂₀_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₃₅ (R R' S S' : B) := ((assocUnit R R' (S' ⊗ S)).symm) ≪≫ (assocUnit R R' (S' ⊗ S))

theorem thetaHLPairCMirror₃₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₃₅ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After FNᵐ and SL-L, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₈₀g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₃₅ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₂₁_eq_HLF₈₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₂₁ R R' S S' = cyclicShiftMirrorThetaHLF₈₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₂₁ cyclicShiftMirrorThetaHLF₈₀g cyclicShiftMirrorThetaHLL₂₂₀ cyclicShiftMirrorThetaHLPair₃₃Y cyclicShiftMirrorThetaHLPairC₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 7. -/
def cyclicShiftMirrorThetaHLF₈₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (whiskerRightIso (Iso.refl (assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S))) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₈₀g_eq_HLF₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₀g R R' S S' = cyclicShiftMirrorThetaHLF₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈₀g cyclicShiftMirrorThetaHLF₈₀
  rw [thetaHLPairCMirror₃₅_eq]

theorem thetaHLDMirror₁₂₆_eq_HLF₈₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLF₈₀ R R' S S' := by
  rw [thetaHLDMirror₁₂₆_eq_HLL₂₂₁, thetaHLLMirror₂₂₁_eq_HLF₈₀g, thetaHLFMirror₈₀g_eq_HLF₈₀]

/-- `HLD₁₂₇` with `HLD₁₂₆` replaced by `HLF₈₀`. -/
def cyclicShiftMirrorThetaHLD₁₂₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLF₈₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₇_eq_HLD₁₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₇ cyclicShiftMirrorThetaHLD₁₂₈
  rw [thetaHLDMirror₁₂₆_eq_HLF₈₀_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₉ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S))) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₉x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)))

theorem thetaHLPairMirror₃₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₉ R R' S S' = cyclicShiftMirrorThetaHLPair₃₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FNᵐ and SL-L, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₈₁g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₃₃_eq_HLF₈₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₃ R R' S S' = cyclicShiftMirrorThetaHLF₈₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₃₃ cyclicShiftMirrorThetaHLF₈₁g cyclicShiftMirrorThetaHLPair₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 8. -/
def cyclicShiftMirrorThetaHLF₈₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₉x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₈₁g_eq_HLF₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₁g R R' S S' = cyclicShiftMirrorThetaHLF₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈₁g cyclicShiftMirrorThetaHLF₈₁
  rw [thetaHLPairMirror₃₉_eq]

theorem thetaHLSegMirror₁₃₃_eq_HLF₈₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₃ R R' S S' = cyclicShiftMirrorThetaHLF₈₁ R R' S S' := by
  rw [thetaHLSegMirror₁₃₃_eq_HLF₈₁g, thetaHLFMirror₈₁g_eq_HLF₈₁]

/-- `HLF₈₀` with `HLSeg₁₃₃` replaced by `HLF₈₁`. -/
def cyclicShiftMirrorThetaHLD₁₂₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₈₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (whiskerRightIso (Iso.refl (assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S))) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₈₀_eq_HLD₁₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈₀ cyclicShiftMirrorThetaHLD₁₂₉
  rw [thetaHLSegMirror₁₃₃_eq_HLF₈₁_d]

/-- `HLD₁₂₈` with `HLF₈₀` replaced by `HLD₁₂₉`. -/
def cyclicShiftMirrorThetaHLD₁₃₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLD₁₂₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₈_eq_HLD₁₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₈ cyclicShiftMirrorThetaHLD₁₃₀
  rw [thetaHLFMirror₈₀_eq_HLD₁₂₉]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₃₆ (R R' S S' : B) := (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪≫ ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm)

theorem thetaHLPairCMirror₃₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₃₆ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₈₂g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHLPairC₃₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLDMirror₁₂₉_eq_HLF₈₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLF₈₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₉ cyclicShiftMirrorThetaHLF₈₂g cyclicShiftMirrorThetaHLF₈₁ cyclicShiftMirrorThetaHLPair₃₉x cyclicShiftMirrorThetaHLPairC₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 8. -/
def cyclicShiftMirrorThetaHLF₈₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) (Iso.refl ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₈₂g_eq_HLF₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₂g R R' S S' = cyclicShiftMirrorThetaHLF₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈₂g cyclicShiftMirrorThetaHLF₈₂
  rw [thetaHLPairCMirror₃₆_eq]

theorem thetaHLDMirror₁₂₉_eq_HLF₈₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLF₈₂ R R' S S' := by
  rw [thetaHLDMirror₁₂₉_eq_HLF₈₂g, thetaHLFMirror₈₂g_eq_HLF₈₂]

/-- `HLD₁₃₀` with `HLD₁₂₉` replaced by `HLF₈₂`. -/
def cyclicShiftMirrorThetaHLD₁₃₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLF₈₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₃₀_eq_HLD₁₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₃₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₃₀ cyclicShiftMirrorThetaHLD₁₃₁
  rw [thetaHLDMirror₁₂₉_eq_HLF₈₂_d]

/-- `HLF₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((braidInterchange R' S R S').symm) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₈₂_eq_HLL₂₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈₂ cyclicShiftMirrorThetaHLL₂₂₂ cyclicShiftMirrorThetaHLPair₃₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₈₂_eq_HLL₂₂₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₂ R R' S S' := by
  rw [thetaHLFMirror₈₂_eq_HLL₂₂₂]

/-- `HLD₁₃₁` with `HLF₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLL₂₂₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₃₁_eq_HLL₂₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₃₁ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₃₁ cyclicShiftMirrorThetaHLL₂₂₃
  rw [thetaHLFMirror₈₂_eq_HLL₂₂₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₄ (R R' S S' : B) :
    assoc R R' (S' ⊗ S) ≅
      assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (R ⊗ R') S' S).symm) (assoc R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S' S) ((pentagonator R R' S' S).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₅ (R R' S S' : B) :
    assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' R (S ⊗ S')) (whiskerRightIso (braidInterchange R' S R S') (assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) (((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' R) S' S) (assocInv (R ⊗ R') S' S)).symm) ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 R) (braid S S') ≪≫ whiskerLeftIso (assocInv R' R (S ⊗ S')) (tensorIdLeft R' R (braid S S'))).symm) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₉₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₄ (R R' S S' : B) :
    assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≅
      (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLSeg₁₃₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₃₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₉₆_eq_HLL₂₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₉₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₉₆ cyclicShiftMirrorThetaHLL₂₂₄ cyclicShiftMirrorThetaHLSeg₁₃₄ cyclicShiftMirrorThetaHLSeg₁₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₉₆_eq_HLL₂₂₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₉₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₄ R R' S S' := by
  rw [thetaHLSegMirror₉₆_eq_HLL₂₂₄]

/-- `HLSeg₁₂₆` with `HLSeg₉₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLL₂₂₄ R R' S S') ≪⊗≫
    whiskerRightIso ((tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm).symm) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₂₆_eq_HLL₂₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₂₆ cyclicShiftMirrorThetaHLL₂₂₅
  rw [thetaHLSegMirror₉₆_eq_HLL₂₂₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLSeg₁₃₅ R R' S S') ≪⊗≫
    whiskerRightIso ((tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm).symm) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLSeg₁₃₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₃₆ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₂₅_eq_HLL₂₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₂₅ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₂₅ cyclicShiftMirrorThetaHLL₂₂₆ cyclicShiftMirrorThetaHLL₂₂₄ cyclicShiftMirrorThetaHLSeg₁₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₂₆_eq_HLL₂₂₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₆ R R' S S' := by
  rw [thetaHLSegMirror₁₂₆_eq_HLL₂₂₅, thetaHLLMirror₂₂₅_eq_HLL₂₂₆]

/-- `HLSeg₁₂₇` with `HLSeg₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₂₂₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₈Y R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₂ R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₂₇_eq_HLL₂₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₂₇ cyclicShiftMirrorThetaHLL₂₂₇
  rw [thetaHLSegMirror₁₂₆_eq_HLL₂₂₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₈Y R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₂ R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLSeg₁₃₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₃₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₂₇_eq_HLL₂₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₂₇ cyclicShiftMirrorThetaHLL₂₂₈ cyclicShiftMirrorThetaHLL₂₂₆ cyclicShiftMirrorThetaHLSeg₁₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₂₇_eq_HLL₂₂₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₈ R R' S S' := by
  rw [thetaHLSegMirror₁₂₇_eq_HLL₂₂₇, thetaHLLMirror₂₂₇_eq_HLL₂₂₈]

/-- `HLD₁₃₁` with `HLSeg₁₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLL₂₂₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLL₂₂₈ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₂₂₃_eq_HLL₂₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₂₃ R R' S S' = cyclicShiftMirrorThetaHLL₂₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₂₃ cyclicShiftMirrorThetaHLL₂₂₉
  rw [thetaHLSegMirror₁₂₇_eq_HLL₂₂₈_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₄₀ (R R' S S' : B) := whiskerRightIso ((braidInterchange R' S R S').symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₃₄ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₄₀x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₃₄ R R' S S') ≪≫ whiskerRightIso ((braidInterchange R' S R S').symm) _

theorem thetaHLPairMirror₄₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄₀ R R' S S' = cyclicShiftMirrorThetaHLPair₄₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 9 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₈₃g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₄₀ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₃₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₂₉_eq_HLF₈₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₂₉ R R' S S' = cyclicShiftMirrorThetaHLF₈₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₂₉ cyclicShiftMirrorThetaHLF₈₃g cyclicShiftMirrorThetaHLL₂₂₂ cyclicShiftMirrorThetaHLL₂₂₈ cyclicShiftMirrorThetaHLPair₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 9. -/
def cyclicShiftMirrorThetaHLF₈₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₄₀x R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₃₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₈₃g_eq_HLF₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈₃g R R' S S' = cyclicShiftMirrorThetaHLF₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈₃g cyclicShiftMirrorThetaHLF₈₃
  rw [thetaHLPairMirror₄₀_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₈ (R R' S S' : B) :
    assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) (((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' R) S' S) (assocInv (R ⊗ R') S' S)).symm) ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 R) (braid S S') ≪≫ whiskerLeftIso (assocInv R' R (S ⊗ S')) (tensorIdLeft R' R (braid S S'))).symm) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₃₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₃₀ (R R' S S' : B) :
    assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' R (S ⊗ S')) (whiskerRightIso (braidInterchange R' S R S') (assocInv (R ⊗ R') S' S)) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₃₅_eq_HLL₂₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₅ R R' S S' = cyclicShiftMirrorThetaHLL₂₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₃₅ cyclicShiftMirrorThetaHLL₂₃₀ cyclicShiftMirrorThetaHLSeg₁₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₃₅_eq_HLL₂₃₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₅ R R' S S' = cyclicShiftMirrorThetaHLL₂₃₀ R R' S S' := by
  rw [thetaHLSegMirror₁₃₅_eq_HLL₂₃₀]

/-- `HLSeg₁₃₆` with `HLSeg₁₃₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₃₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLL₂₃₀ R R' S S') ≪⊗≫
    whiskerRightIso ((tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm).symm) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₃₆_eq_HLL₂₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₃₆ cyclicShiftMirrorThetaHLL₂₃₁
  rw [thetaHLSegMirror₁₃₅_eq_HLL₂₃₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    whiskerRightIso ((tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm).symm) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₃₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₃₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (braidInterchange R' S R S') (assocInv (R ⊗ R') S' S)) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₉ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
