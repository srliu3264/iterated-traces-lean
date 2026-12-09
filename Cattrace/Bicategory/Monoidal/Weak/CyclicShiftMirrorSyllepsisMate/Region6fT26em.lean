import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26el

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 7

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 6: cancel (assocCounit (R ⊗ R') S S').symm with step 61 (right, 1 runs)
* reduction step 7: cancel (tensorIdRight (braid R' R) S S').symm with step 59 (right, 1 runs)
* reduction step 8: cancel (assocUnit R' R (S ⊗ S')).symm with step 53 (right, 1 runs)
* reduction step 9: cancel pentagonator R' R S S' with step 52 (right, 1 runs)

Continued in Region6fT26en.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁_eq_HLF₁₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁ cyclicShiftMirrorThetaHLF₁₂g cyclicShiftMirrorThetaHLPair₆x cyclicShiftMirrorThetaHLSeg₃₇ cyclicShiftMirrorThetaHLPairC₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 6. -/
def cyclicShiftMirrorThetaHLF₁₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₆Y R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂g_eq_HLF₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂g R R' S S' = cyclicShiftMirrorThetaHLF₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂g cyclicShiftMirrorThetaHLF₁₂
  rw [thetaHLPairCMirror₆_eq]

theorem thetaHLFMirror₁₁_eq_HLF₁₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₂ R R' S S' := by
  rw [thetaHLFMirror₁₁_eq_HLF₁₂g, thetaHLFMirror₁₂g_eq_HLF₁₂]

/-- `HLD₂₂` with `HLF₁₁` replaced by `HLF₁₂`. -/
def cyclicShiftMirrorThetaHLD₂₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₁₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₂_eq_HLD₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₂ R R' S S' = cyclicShiftMirrorThetaHLD₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₂ cyclicShiftMirrorThetaHLD₂₄
  rw [thetaHLFMirror₁₁_eq_HLF₁₂_d]

/-- `HLD₂₃` with `HLD₂₂` replaced by `HLD₂₄`. -/
def cyclicShiftMirrorThetaHLD₂₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₂₄ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₃_eq_HLD₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₃ R R' S S' = cyclicShiftMirrorThetaHLD₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₃ cyclicShiftMirrorThetaHLD₂₅
  rw [thetaHLDMirror₂₂_eq_HLD₂₄]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₇ (R R' S S' : B) := whiskerLeftIso _ ((tensorIdRight (braid R' R) S S').symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₇x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') _ ≪≫ whiskerLeftIso _ ((tensorIdRight (braid R' R) S S').symm)

theorem thetaHLPairMirror₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₇ R R' S S' = cyclicShiftMirrorThetaHLPair₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (tensorIdRight (braid R' R) S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPairMirror₆Y_eq_HLF₁₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆Y R R' S S' = cyclicShiftMirrorThetaHLF₁₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₆Y cyclicShiftMirrorThetaHLF₁₃g cyclicShiftMirrorThetaHLPair₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 7. -/
def cyclicShiftMirrorThetaHLF₁₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₇x R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (tensorIdRight (braid R' R) S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃g_eq_HLF₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃g R R' S S' = cyclicShiftMirrorThetaHLF₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃g cyclicShiftMirrorThetaHLF₁₃
  rw [thetaHLPairMirror₇_eq]

theorem thetaHLPairMirror₆Y_eq_HLF₁₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆Y R R' S S' = cyclicShiftMirrorThetaHLF₁₃ R R' S S' := by
  rw [thetaHLPairMirror₆Y_eq_HLF₁₃g, thetaHLFMirror₁₃g_eq_HLF₁₃]

/-- `HLF₁₂` with `HLPair₆Y` replaced by `HLF₁₃`. -/
def cyclicShiftMirrorThetaHLD₂₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₁₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂_eq_HLD₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂ R R' S S' = cyclicShiftMirrorThetaHLD₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂ cyclicShiftMirrorThetaHLD₂₆
  rw [thetaHLPairMirror₆Y_eq_HLF₁₃_d]

/-- `HLD₂₄` with `HLF₁₂` replaced by `HLD₂₆`. -/
def cyclicShiftMirrorThetaHLD₂₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₂₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₄_eq_HLD₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₄ R R' S S' = cyclicShiftMirrorThetaHLD₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₄ cyclicShiftMirrorThetaHLD₂₇
  rw [thetaHLFMirror₁₂_eq_HLD₂₆]

/-- `HLD₂₅` with `HLD₂₄` replaced by `HLD₂₇`. -/
def cyclicShiftMirrorThetaHLD₂₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₂₇ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₅_eq_HLD₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₅ R R' S S' = cyclicShiftMirrorThetaHLD₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₅ cyclicShiftMirrorThetaHLD₂₈
  rw [thetaHLDMirror₂₄_eq_HLD₂₇]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₇ (R R' S S' : B) := ((tensorIdRight (braid R' R) S S').symm) ≪≫ (tensorIdRight (braid R' R) S S')

theorem thetaHLPairCMirror₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₇ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₄g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLPairC₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₃_eq_HLF₁₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃ cyclicShiftMirrorThetaHLF₁₄g cyclicShiftMirrorThetaHLPair₇x cyclicShiftMirrorThetaHLPairC₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 7. -/
def cyclicShiftMirrorThetaHLF₁₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₄g_eq_HLF₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄g R R' S S' = cyclicShiftMirrorThetaHLF₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄g cyclicShiftMirrorThetaHLF₁₄
  rw [thetaHLPairCMirror₇_eq]

theorem thetaHLFMirror₁₃_eq_HLF₁₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₄ R R' S S' := by
  rw [thetaHLFMirror₁₃_eq_HLF₁₄g, thetaHLFMirror₁₄g_eq_HLF₁₄]

/-- `HLD₂₆` with `HLF₁₃` replaced by `HLF₁₄`. -/
def cyclicShiftMirrorThetaHLD₂₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₁₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₆_eq_HLD₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₆ R R' S S' = cyclicShiftMirrorThetaHLD₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₆ cyclicShiftMirrorThetaHLD₂₉
  rw [thetaHLFMirror₁₃_eq_HLF₁₄_d]

/-- `HLD₂₇` with `HLD₂₆` replaced by `HLD₂₉`. -/
def cyclicShiftMirrorThetaHLD₃₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₂₉ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₇_eq_HLD₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₇ R R' S S' = cyclicShiftMirrorThetaHLD₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₇ cyclicShiftMirrorThetaHLD₃₀
  rw [thetaHLDMirror₂₆_eq_HLD₂₉]

/-- `HLD₂₈` with `HLD₂₇` replaced by `HLD₃₀`. -/
def cyclicShiftMirrorThetaHLD₃₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₃₀ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₈_eq_HLD₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₈ R R' S S' = cyclicShiftMirrorThetaHLD₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₈ cyclicShiftMirrorThetaHLD₃₁
  rw [thetaHLDMirror₂₇_eq_HLD₃₀]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S) S').symm) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (pentagonator R' R S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₈ R R' S S') (assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') ((assocUnit R' R (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₂₇_eq_HLL₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₂₇ cyclicShiftMirrorThetaHLL₅₇ cyclicShiftMirrorThetaHLSeg₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₂₇_eq_HLL₅₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₂₇ R R' S S' = cyclicShiftMirrorThetaHLL₅₇ R R' S S' := by
  rw [thetaHLSegMirror₂₇_eq_HLL₅₇]

/-- `HLPair₅Y` with `HLSeg₂₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHLL₅₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLSeg₃₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₅Y_eq_HLL₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅Y R R' S S' = cyclicShiftMirrorThetaHLL₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₅Y cyclicShiftMirrorThetaHLL₅₈
  rw [thetaHLSegMirror₂₇_eq_HLL₅₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₈ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') ((assocUnit R' R (S ⊗ S')).symm)) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₈x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') ((assocUnit R' R (S ⊗ S')).symm))

theorem thetaHLPairMirror₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₈ R R' S S' = cyclicShiftMirrorThetaHLPair₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₅g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₈ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLSeg₃₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₅₈_eq_HLF₁₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₅₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₅₈ cyclicShiftMirrorThetaHLF₁₅g cyclicShiftMirrorThetaHLL₅₇ cyclicShiftMirrorThetaHLPair₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 8. -/
def cyclicShiftMirrorThetaHLF₁₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₈ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₈x R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLSeg₃₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₅g_eq_HLF₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₅g R R' S S' = cyclicShiftMirrorThetaHLF₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₅g cyclicShiftMirrorThetaHLF₁₅
  rw [thetaHLPairMirror₈_eq]

theorem thetaHLPairMirror₅Y_eq_HLF₁₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅Y R R' S S' = cyclicShiftMirrorThetaHLF₁₅ R R' S S' := by
  rw [thetaHLPairMirror₅Y_eq_HLL₅₈, thetaHLLMirror₅₈_eq_HLF₁₅g, thetaHLFMirror₁₅g_eq_HLF₁₅]

/-- `HLF₁₄` with `HLPair₅Y` replaced by `HLF₁₅`. -/
def cyclicShiftMirrorThetaHLD₃₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₁₅ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₄_eq_HLD₃₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄ R R' S S' = cyclicShiftMirrorThetaHLD₃₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄ cyclicShiftMirrorThetaHLD₃₂
  rw [thetaHLPairMirror₅Y_eq_HLF₁₅_d]

/-- `HLD₂₉` with `HLF₁₄` replaced by `HLD₃₂`. -/
def cyclicShiftMirrorThetaHLD₃₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₉_eq_HLD₃₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₉ R R' S S' = cyclicShiftMirrorThetaHLD₃₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₉ cyclicShiftMirrorThetaHLD₃₃
  rw [thetaHLFMirror₁₄_eq_HLD₃₂]

/-- `HLD₃₀` with `HLD₂₉` replaced by `HLD₃₃`. -/
def cyclicShiftMirrorThetaHLD₃₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₃₃ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₀_eq_HLD₃₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₀ R R' S S' = cyclicShiftMirrorThetaHLD₃₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₀ cyclicShiftMirrorThetaHLD₃₄
  rw [thetaHLDMirror₂₉_eq_HLD₃₃]

/-- `HLD₃₁` with `HLD₃₀` replaced by `HLD₃₄`. -/
def cyclicShiftMirrorThetaHLD₃₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₃₄ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₁_eq_HLD₃₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₁ R R' S S' = cyclicShiftMirrorThetaHLD₃₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₁ cyclicShiftMirrorThetaHLD₃₅
  rw [thetaHLDMirror₃₀_eq_HLD₃₄]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≅
      𝟙 (R' ⊗ (R ⊗ (S ⊗ S'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) ((pentagonator R' R S S').symm) ≪⊗≫
    compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S) S') (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₃₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≅
      assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (assocUnit R' R (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₉ R R' S S') (assocInv R' R (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₃₄_eq_HLL₅₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₄ R R' S S' = cyclicShiftMirrorThetaHLL₅₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₃₄ cyclicShiftMirrorThetaHLL₅₉ cyclicShiftMirrorThetaHLSeg₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₃₄_eq_HLL₅₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₄ R R' S S' = cyclicShiftMirrorThetaHLL₅₉ R R' S S' := by
  rw [thetaHLSegMirror₃₄_eq_HLL₅₉]

/-- `HLF₁₅` with `HLSeg₃₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₈ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₈x R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLL₅₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₅_eq_HLL₆₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₅ R R' S S' = cyclicShiftMirrorThetaHLL₆₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₅ cyclicShiftMirrorThetaHLL₆₀
  rw [thetaHLSegMirror₃₄_eq_HLL₅₉_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₈ (R R' S S' : B) := ((assocUnit R' R (S ⊗ S')).symm) ≪≫ (assocUnit R' R (S ⊗ S'))

theorem thetaHLPairCMirror₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₆g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₈ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (cyclicShiftMirrorThetaHLPairC₈ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₉ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₆₀_eq_HLF₁₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₆₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₆₀ cyclicShiftMirrorThetaHLF₁₆g cyclicShiftMirrorThetaHLPair₈x cyclicShiftMirrorThetaHLL₅₉ cyclicShiftMirrorThetaHLPairC₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 8. -/
def cyclicShiftMirrorThetaHLF₁₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₈ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (Iso.refl (assoc R' R (S ⊗ S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₉ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₆g_eq_HLF₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₆g R R' S S' = cyclicShiftMirrorThetaHLF₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₆g cyclicShiftMirrorThetaHLF₁₆
  rw [thetaHLPairCMirror₈_eq]

theorem thetaHLFMirror₁₅_eq_HLF₁₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₅ R R' S S' = cyclicShiftMirrorThetaHLF₁₆ R R' S S' := by
  rw [thetaHLFMirror₁₅_eq_HLL₆₀, thetaHLLMirror₆₀_eq_HLF₁₆g, thetaHLFMirror₁₆g_eq_HLF₁₆]

/-- `HLD₃₂` with `HLF₁₅` replaced by `HLF₁₆`. -/
def cyclicShiftMirrorThetaHLD₃₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₁₆ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₂_eq_HLD₃₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₂ R R' S S' = cyclicShiftMirrorThetaHLD₃₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₂ cyclicShiftMirrorThetaHLD₃₆
  rw [thetaHLFMirror₁₅_eq_HLF₁₆_d]

/-- `HLD₃₃` with `HLD₃₂` replaced by `HLD₃₆`. -/
def cyclicShiftMirrorThetaHLD₃₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₃₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₃_eq_HLD₃₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₃ R R' S S' = cyclicShiftMirrorThetaHLD₃₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₃ cyclicShiftMirrorThetaHLD₃₇
  rw [thetaHLDMirror₃₂_eq_HLD₃₆]

/-- `HLD₃₄` with `HLD₃₃` replaced by `HLD₃₇`. -/
def cyclicShiftMirrorThetaHLD₃₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₃₇ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₄_eq_HLD₃₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₄ R R' S S' = cyclicShiftMirrorThetaHLD₃₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₄ cyclicShiftMirrorThetaHLD₃₈
  rw [thetaHLDMirror₃₃_eq_HLD₃₇]

/-- `HLD₃₅` with `HLD₃₄` replaced by `HLD₃₈`. -/
def cyclicShiftMirrorThetaHLD₃₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₃₈ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₅_eq_HLD₃₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₅ R R' S S' = cyclicShiftMirrorThetaHLD₃₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₅ cyclicShiftMirrorThetaHLD₃₉
  rw [thetaHLDMirror₃₄_eq_HLD₃₈]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₀ (R R' S S' : B) :
    𝟙 (R' ⊗ ((R ⊗ S) ⊗ S')) ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    (assocCounit R' (R ⊗ S) S').symm ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S) S').symm) (assoc R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₃₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₁ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (pentagonator R' R S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₃₈_eq_HLL₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₈ R R' S S' = cyclicShiftMirrorThetaHLL₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₃₈ cyclicShiftMirrorThetaHLL₆₁ cyclicShiftMirrorThetaHLSeg₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₃₈_eq_HLL₆₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₈ R R' S S' = cyclicShiftMirrorThetaHLL₆₁ R R' S S' := by
  rw [thetaHLSegMirror₃₈_eq_HLL₆₁]

/-- `HLF₁₆` with `HLSeg₃₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLL₆₁ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (Iso.refl (assoc R' R (S ⊗ S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₉ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₆_eq_HLL₆₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₆ R R' S S' = cyclicShiftMirrorThetaHLL₆₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₆ cyclicShiftMirrorThetaHLL₆₂
  rw [thetaHLSegMirror₃₈_eq_HLL₆₁_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₉ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assocInv R' R S ⊗ₘ 𝟙 S')) (pentagonator R' R S S')) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₉x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assocInv R' R S ⊗ₘ 𝟙 S')) (pentagonator R' R S S'))

theorem thetaHLPairMirror₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₉ R R' S S' = cyclicShiftMirrorThetaHLPair₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 9 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₇g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₉ R R' S S') (assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₉ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₆₂_eq_HLF₁₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₆₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₆₂ cyclicShiftMirrorThetaHLF₁₇g cyclicShiftMirrorThetaHLL₆₁ cyclicShiftMirrorThetaHLPair₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 9. -/
def cyclicShiftMirrorThetaHLF₁₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₉x R R' S S') (assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₉ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₇g_eq_HLF₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₇g R R' S S' = cyclicShiftMirrorThetaHLF₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₇g cyclicShiftMirrorThetaHLF₁₇
  rw [thetaHLPairMirror₉_eq]

theorem thetaHLFMirror₁₆_eq_HLF₁₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₆ R R' S S' = cyclicShiftMirrorThetaHLF₁₇ R R' S S' := by
  rw [thetaHLFMirror₁₆_eq_HLL₆₂, thetaHLLMirror₆₂_eq_HLF₁₇g, thetaHLFMirror₁₇g_eq_HLF₁₇]

/-- `HLD₃₆` with `HLF₁₆` replaced by `HLF₁₇`. -/
def cyclicShiftMirrorThetaHLD₄₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₁₇ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₆_eq_HLD₄₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₆ R R' S S' = cyclicShiftMirrorThetaHLD₄₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₆ cyclicShiftMirrorThetaHLD₄₀
  rw [thetaHLFMirror₁₆_eq_HLF₁₇_d]

/-- `HLD₃₇` with `HLD₃₆` replaced by `HLD₄₀`. -/
def cyclicShiftMirrorThetaHLD₄₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₄₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
