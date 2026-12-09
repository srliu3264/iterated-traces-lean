import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ez

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 21

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* **FNᵐ** (`braid_kill_through_interchange_right_eq S S' R' R`, BrickKillInterchange, read from right to left): the far move `braidInterchange R' S' R S` and the block kill in the slot `(R' ⊗ R) ⊗ −` become r4ᵐ's far move `(braidInterchange R' S R S')⁻¹` and the block kill in the slot `(R ⊗ R') ⊗ −`
* SL-L at `(R, R', syllepsis S S')` on the inverse of r5ᵐ's kill: the inverse block kill in the slot `(R ⊗ R') ⊗ −` behind `a•_{R,R',S⊗S'}`, two unit constraints, two last-slot naturalities of `a•`
* reduction step 1: exchange blocks [29,30) and [30,31) (L) to enable a cancellation
* reduction step 2: slide (assocCounit R R' (S' ⊗ S)).symm after, then cancel; cancel (assocInvNat (𝟙 R) (𝟙 R') (braid S S')).symm with step 31 (right, 1 runs)

Continued in Region6fT26fb.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPairMirror₃₀Y_eq_HLL₂₀₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₀Y R R' S S' = cyclicShiftMirrorThetaHLL₂₀₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₃₀Y cyclicShiftMirrorThetaHLL₂₀₂ cyclicShiftMirrorThetaHLSeg₁₁₈ cyclicShiftMirrorThetaHLSeg₁₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPairMirror₃₀Y_eq_HLL₂₀₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₀Y R R' S S' = cyclicShiftMirrorThetaHLL₂₀₂ R R' S S' := by
  rw [thetaHLPairMirror₃₀Y_eq_HLL₂₀₂]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₁ (R R' S S' : B) := whiskerLeftIso _ (braidInterchange R' S' R S) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₁x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') _ ≪≫ whiskerLeftIso _ (braidInterchange R' S' R S)

theorem thetaHLPairMirror₃₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₁ R R' S S' = cyclicShiftMirrorThetaHLPair₃₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The far move moved next to the block kill — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₆₇g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₁₉_eq_HLF₆₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₆₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₁₉ cyclicShiftMirrorThetaHLF₆₇g cyclicShiftMirrorThetaHLPair₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The far move moved next to the block kill. -/
def cyclicShiftMirrorThetaHLF₆₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₁x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₆₇g_eq_HLF₆₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₆₇g R R' S S' = cyclicShiftMirrorThetaHLF₆₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₆₇g cyclicShiftMirrorThetaHLF₆₇
  rw [thetaHLPairMirror₃₁_eq]

theorem thetaHLSegMirror₁₁₉_eq_HLF₆₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₆₇ R R' S S' := by
  rw [thetaHLSegMirror₁₁₉_eq_HLF₆₇g, thetaHLFMirror₆₇g_eq_HLF₆₇]

/-- `HLL₂₀₂` with `HLSeg₁₁₉` replaced by `HLF₆₇`. -/
def cyclicShiftMirrorThetaHLD₁₁₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHLF₆₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S S')) ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₂₀₂_eq_HLD₁₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₀₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₀₂ cyclicShiftMirrorThetaHLD₁₁₆
  rw [thetaHLSegMirror₁₁₉_eq_HLF₆₇_d]

theorem thetaHLPairMirror₃₀Y_eq_HLD₁₁₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₀Y R R' S S' = cyclicShiftMirrorThetaHLD₁₁₆ R R' S S' := by
  rw [thetaHLPairMirror₃₀Y_eq_HLL₂₀₂_cut, thetaHLLMirror₂₀₂_eq_HLD₁₁₆]

/-- `HLF₆₆` with `HLPair₃₀Y` replaced by `HLD₁₁₆`. -/
def cyclicShiftMirrorThetaHLD₁₁₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₁₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₁₆ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₁₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₆₆_eq_HLD₁₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₆₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₆₆ cyclicShiftMirrorThetaHLD₁₁₇
  rw [thetaHLPairMirror₃₀Y_eq_HLD₁₁₆_d]

/-- FNᵐ at `(S, S', R', R)`, from right to left — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLB₃g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ((Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (R' ⊗ R) ⊗ₘ braid S S') (braidInterchange R' S' R S) ≪⊗≫ whiskerRightIso (whiskerLeftEquivCounit (R' ⊗ R) (syllepsis S S')) (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≪⊗≫ Iso.refl _ : (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅ braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLDMirror₁₁₆_eq_HLB₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₁₆ R R' S S' = cyclicShiftMirrorThetaHLB₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₁₆ cyclicShiftMirrorThetaHLB₃g cyclicShiftMirrorThetaHLF₆₇ cyclicShiftMirrorThetaHLPair₃₁x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- FNᵐ at `(S, S', R', R)`, from right to left. -/
def cyclicShiftMirrorThetaHLB₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange R' S R S').symm (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≪⊗≫ whiskerLeftIso (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S')) ≪⊗≫ Iso.refl _ : (𝟙 (R' ⊗ R) ⊗ₘ braid S S') ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅ braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLBMirror₃g_eq_HLB₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLB₃g R R' S S' = cyclicShiftMirrorThetaHLB₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLB₃g cyclicShiftMirrorThetaHLB₃
  rw [← braid_kill_through_interchange_right_eq S S' R' R]

theorem thetaHLDMirror₁₁₆_eq_HLB₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₁₆ R R' S S' = cyclicShiftMirrorThetaHLB₃ R R' S S' := by
  rw [thetaHLDMirror₁₁₆_eq_HLB₃g, thetaHLBMirror₃g_eq_HLB₃]

/-- `HLD₁₁₇` with `HLD₁₁₆` replaced by `HLB₃`. -/
def cyclicShiftMirrorThetaHLD₁₁₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₁₃ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLB₃ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (whiskerRightIso (Iso.refl (𝟙 _)) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₁₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₁₇_eq_HLD₁₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₁₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₁₇ cyclicShiftMirrorThetaHLD₁₁₈
  rw [thetaHLDMirror₁₁₆_eq_HLB₃_d]

/-- SL-L at `(R, R', syllepsis S S')`: the nested kill in the slot `R ⊗ (R' ⊗ −)` against the block kill in the slot `(R ⊗ R') ⊗ −`, the two last-slot naturalities of `a•` and two unit constraints — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLB₄g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) ((whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S S'))) (assocInv R R' (S ⊗ S')) ≪≫ λ_ (assocInv R R' (S ⊗ S'))).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S S')) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLB₃ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₁₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLDMirror₁₁₈_eq_HLB₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₁₈ R R' S S' = cyclicShiftMirrorThetaHLB₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₁₈ cyclicShiftMirrorThetaHLB₄g cyclicShiftMirrorThetaHLSeg₁₁₃ cyclicShiftMirrorThetaHLSeg₁₀₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- SL-L at `(R, R', syllepsis S S')`: the nested kill in the slot `R ⊗ (R' ⊗ −)` against the block kill in the slot `(R ⊗ R') ⊗ −`, the two last-slot naturalities of `a•` and two unit constraints. -/
def cyclicShiftMirrorThetaHLB₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ((whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ((whiskerRightIso (tensorIdLeft R R' (braid S S')) ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≪≫ whiskerLeftIso (𝟙 (R ⊗ R') ⊗ₘ braid S S') (tensorIdLeft R R' (braid S' S))).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S S')) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLB₃ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₁₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLBMirror₄g_eq_HLB₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLB₄g R R' S S' = cyclicShiftMirrorThetaHLB₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLB₄g cyclicShiftMirrorThetaHLB₄
  rw [show (whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S S'))) (assocInv R R' (S ⊗ S')) ≪≫ λ_ (assocInv R R' (S ⊗ S'))).symm = _ from congrArg Iso.symm (whiskerLeftEquivCounit_nested_eq R R' (syllepsis S S'))]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₂₀ (R R' S S' : B) :
    assocInv R R' (S ⊗ S') ≅
      (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R R' (S ⊗ S')) ((whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S')).symm) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S ⊗ S')) ((whiskerRightIso (tensorIdLeft R R' (braid S S')) ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≪≫ whiskerLeftIso (𝟙 (R ⊗ R') ⊗ₘ braid S S') (tensorIdLeft R R' (braid S' S))).symm) ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₂₁ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm ≪⊗≫
    whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₂₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≅
      (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 R') (braid S S')) (assoc R R' (S' ⊗ S))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLB₃ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S)) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₁₇ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLB₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₀₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (cyclicShiftMirrorThetaHLSeg₁₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) (cyclicShiftMirrorThetaHLSeg₁₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLBMirror₄_eq_HLL₂₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLB₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLB₄ cyclicShiftMirrorThetaHLL₂₀₃ cyclicShiftMirrorThetaHLSeg₁₂₀ cyclicShiftMirrorThetaHLSeg₁₂₁ cyclicShiftMirrorThetaHLSeg₁₂₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLBMirror₄_eq_HLL₂₀₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLB₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₀₃ R R' S S' := by
  rw [thetaHLBMirror₄_eq_HLL₂₀₃]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₂ (R R' S S' : B) := whiskerLeftIso _ ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪≫ whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₂x (R R' S S' : B) := whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) _ ≪≫ whiskerLeftIso _ ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm)

theorem thetaHLPairMirror₃₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₂ R R' S S' = cyclicShiftMirrorThetaHLPair₃₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FNᵐ and SL-L, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₆₈g (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₂₁_eq_HLF₆₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₁ R R' S S' = cyclicShiftMirrorThetaHLF₆₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₂₁ cyclicShiftMirrorThetaHLF₆₈g cyclicShiftMirrorThetaHLPair₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 1. -/
def cyclicShiftMirrorThetaHLF₆₈ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₂x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₆₈g_eq_HLF₆₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₆₈g R R' S S' = cyclicShiftMirrorThetaHLF₆₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₆₈g cyclicShiftMirrorThetaHLF₆₈
  rw [thetaHLPairMirror₃₂_eq]

theorem thetaHLSegMirror₁₂₁_eq_HLF₆₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₁ R R' S S' = cyclicShiftMirrorThetaHLF₆₈ R R' S S' := by
  rw [thetaHLSegMirror₁₂₁_eq_HLF₆₈g, thetaHLFMirror₆₈g_eq_HLF₆₈]

/-- `HLL₂₀₃` with `HLSeg₁₂₁` replaced by `HLF₆₈`. -/
def cyclicShiftMirrorThetaHLD₁₁₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (cyclicShiftMirrorThetaHLSeg₁₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) (cyclicShiftMirrorThetaHLF₆₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₂₀₃_eq_HLD₁₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₀₃ R R' S S' = cyclicShiftMirrorThetaHLD₁₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₀₃ cyclicShiftMirrorThetaHLD₁₁₉
  rw [thetaHLSegMirror₁₂₁_eq_HLF₆₈_d]

/-- After FNᵐ and SL-L, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₆₉g (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) (assocInv R R' (S' ⊗ S))) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₆₈_eq_HLF₆₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₆₈ R R' S S' = cyclicShiftMirrorThetaHLF₆₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₆₈ cyclicShiftMirrorThetaHLF₆₉g cyclicShiftMirrorThetaHLPair₃₂x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 2. -/
def cyclicShiftMirrorThetaHLF₆₉ (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assocInv R R' (S' ⊗ S)) ≪≫ (ρ_ (assocInv R R' (S' ⊗ S))).symm ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (assocUnit R R' (S' ⊗ S)) ≪≫ (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R R' (S' ⊗ S) ≫ assoc R R' (S' ⊗ S)) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₆₉g_eq_HLF₆₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₆₉g R R' S S' = cyclicShiftMirrorThetaHLF₆₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₆₉g cyclicShiftMirrorThetaHLF₆₉
  rw [show whiskerRightIso ((assocCounit R R' (S' ⊗ S)).symm) (assocInv R R' (S' ⊗ S)) = λ_ (assocInv R R' (S' ⊗ S)) ≪≫ (ρ_ (assocInv R R' (S' ⊗ S))).symm ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (assocUnit R R' (S' ⊗ S)) ≪≫ (α_ (assocInv R R' (S' ⊗ S)) (assoc R R' (S' ⊗ S)) (assocInv R R' (S' ⊗ S))).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit R R' (S' ⊗ S)).symm) ((assocUnit R R' (S' ⊗ S)).symm) ((by have h := (assocInvAdj R R' (S' ⊗ S)).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

theorem thetaHLFMirror₆₈_eq_HLF₆₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₆₈ R R' S S' = cyclicShiftMirrorThetaHLF₆₉ R R' S S' := by
  rw [thetaHLFMirror₆₈_eq_HLF₆₉g, thetaHLFMirror₆₉g_eq_HLF₆₉]

/-- `HLD₁₁₉` with `HLF₆₈` replaced by `HLF₆₉`. -/
def cyclicShiftMirrorThetaHLD₁₂₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (cyclicShiftMirrorThetaHLSeg₁₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) (cyclicShiftMirrorThetaHLF₆₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₁₉_eq_HLD₁₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₁₉ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₁₉ cyclicShiftMirrorThetaHLD₁₂₀
  rw [thetaHLFMirror₆₈_eq_HLF₆₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₂₃ (R R' S S' : B) :
    𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅
      ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S S') ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S')).symm ≪⊗≫
    ((whiskerRightIso (tensorIdLeft R R' (braid S S')) ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≪≫ whiskerLeftIso (𝟙 (R ⊗ R') ⊗ₘ braid S S') (tensorIdLeft R R' (braid S' S))).symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₀₄ (R R' S S' : B) :
    assocInv R R' (S ⊗ S') ≅
      (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S')) ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R R' (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₂₀_eq_HLL₂₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₂₀ cyclicShiftMirrorThetaHLL₂₀₄ cyclicShiftMirrorThetaHLSeg₁₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₂₀_eq_HLL₂₀₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₀₄ R R' S S' := by
  rw [thetaHLSegMirror₁₂₀_eq_HLL₂₀₄]

/-- `HLD₁₂₀` with `HLSeg₁₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₀₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (cyclicShiftMirrorThetaHLL₂₀₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S S'))) (cyclicShiftMirrorThetaHLF₆₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₀_eq_HLL₂₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₀ R R' S S' = cyclicShiftMirrorThetaHLL₂₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₀ cyclicShiftMirrorThetaHLL₂₀₅
  rw [thetaHLSegMirror₁₂₀_eq_HLL₂₀₄_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₃₃Y (R R' S S' : B) :
    ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) ≅
      assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit R R' (S' ⊗ S)) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) ((assocInvNat (𝟙 R) (𝟙 R') (braid S' S)).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₃ (R R' S S' : B) := whiskerRightIso ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₃x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪≫ whiskerRightIso ((assocInvNat (𝟙 R) (𝟙 R') (braid S S')).symm) _

theorem thetaHLPairMirror₃₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₃ R R' S S' = cyclicShiftMirrorThetaHLPair₃₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₇₀g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (cyclicShiftMirrorThetaHLPair₃₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
