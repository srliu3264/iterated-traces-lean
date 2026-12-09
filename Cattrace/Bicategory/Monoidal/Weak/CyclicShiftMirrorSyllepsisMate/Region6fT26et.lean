import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26es

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 14

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 20: cancel assocCounit R' (S ⊗ R) S' with step 43 (right, 1 runs)
* reduction step 21: cancel whiskerRightEquivCounit (assocCounit R' S R) S' with step 42 (right, 1 runs)

Continued in Region6fT26eu.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₂₇_eq_HLF₄₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₂₇ R R' S S' = cyclicShiftMirrorThetaHLF₄₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₂₇ cyclicShiftMirrorThetaHLF₄₂g cyclicShiftMirrorThetaHLL₁₂₆ cyclicShiftMirrorThetaHLPair₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 20. -/
def cyclicShiftMirrorThetaHLF₄₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₉x R R' S S') ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₂g_eq_HLF₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₂g R R' S S' = cyclicShiftMirrorThetaHLF₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₂g cyclicShiftMirrorThetaHLF₄₂
  rw [thetaHLPairMirror₁₉_eq]

theorem thetaHLFMirror₄₁_eq_HLF₄₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₁ R R' S S' = cyclicShiftMirrorThetaHLF₄₂ R R' S S' := by
  rw [thetaHLFMirror₄₁_eq_HLL₁₂₇, thetaHLLMirror₁₂₇_eq_HLF₄₂g, thetaHLFMirror₄₂g_eq_HLF₄₂]

/-- `HLD₉₂` with `HLF₄₁` replaced by `HLF₄₂`. -/
def cyclicShiftMirrorThetaHLD₉₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₄₂ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLF₃₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₉₂_eq_HLD₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₉₂ R R' S S' = cyclicShiftMirrorThetaHLD₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₉₂ cyclicShiftMirrorThetaHLD₉₃
  rw [thetaHLFMirror₄₁_eq_HLF₄₂_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₇₅ (R R' S S' : B) :
    assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≅
      𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R' S R S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ S) R S') (assocUnit R' S (R ⊗ S'))).symm) ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R' S R) S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₆₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₂₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≅
      assocInv R' (S ⊗ R) S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R' (S ⊗ R) S').symm) ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (cyclicShiftMirrorThetaHLSeg₇₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₆₉_eq_HLL₁₂₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₆₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₂₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₆₉ cyclicShiftMirrorThetaHLL₁₂₈ cyclicShiftMirrorThetaHLSeg₇₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₆₉_eq_HLL₁₂₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₆₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₂₈ R R' S S' := by
  rw [thetaHLSegMirror₆₉_eq_HLL₁₂₈]

/-- `HLSeg₇₀` with `HLSeg₆₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₂₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₁₂₈ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S') ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₇₀_eq_HLL₁₂₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₀ R R' S S' = cyclicShiftMirrorThetaHLL₁₂₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₀ cyclicShiftMirrorThetaHLL₁₂₉
  rw [thetaHLSegMirror₆₉_eq_HLL₁₂₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₇₆ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₅ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R' (S ⊗ R) S').symm) ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S') ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₇₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₂₉_eq_HLL₁₃₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₂₉ cyclicShiftMirrorThetaHLL₁₃₀ cyclicShiftMirrorThetaHLL₁₂₈ cyclicShiftMirrorThetaHLSeg₇₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₀_eq_HLL₁₃₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₀ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₀ R R' S S' := by
  rw [thetaHLSegMirror₇₀_eq_HLL₁₂₉, thetaHLLMirror₁₂₉_eq_HLL₁₃₀]

/-- `HLF₄₂` with `HLSeg₇₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₉x R R' S S') ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₃₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₂_eq_HLL₁₃₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₂ cyclicShiftMirrorThetaHLL₁₃₁
  rw [thetaHLSegMirror₇₀_eq_HLL₁₃₀_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₂₀ (R R' S S' : B) := (assocCounit R' (S ⊗ R) S') ≪≫ ((assocCounit R' (S ⊗ R) S').symm)

theorem thetaHLPairCMirror₂₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₂₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₄₃g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₂₀ R R' S S') ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₃₁_eq_HLF₄₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₃₁ R R' S S' = cyclicShiftMirrorThetaHLF₄₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₃₁ cyclicShiftMirrorThetaHLF₄₃g cyclicShiftMirrorThetaHLPair₁₉x cyclicShiftMirrorThetaHLL₁₃₀ cyclicShiftMirrorThetaHLPairC₂₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 20. -/
def cyclicShiftMirrorThetaHLF₄₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (Iso.refl (assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S')) ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₃g_eq_HLF₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₃g R R' S S' = cyclicShiftMirrorThetaHLF₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₃g cyclicShiftMirrorThetaHLF₄₃
  rw [thetaHLPairCMirror₂₀_eq]

theorem thetaHLFMirror₄₂_eq_HLF₄₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₂ R R' S S' = cyclicShiftMirrorThetaHLF₄₃ R R' S S' := by
  rw [thetaHLFMirror₄₂_eq_HLL₁₃₁, thetaHLLMirror₁₃₁_eq_HLF₄₃g, thetaHLFMirror₄₃g_eq_HLF₄₃]

/-- `HLD₉₃` with `HLF₄₂` replaced by `HLF₄₃`. -/
def cyclicShiftMirrorThetaHLD₉₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₄₃ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLF₃₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₉₃_eq_HLD₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₉₃ R R' S S' = cyclicShiftMirrorThetaHLD₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₉₃ cyclicShiftMirrorThetaHLD₉₄
  rw [thetaHLFMirror₄₂_eq_HLF₄₃_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₇₇ (R R' S S' : B) :
    𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') ≅
      (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    (whiskerRightEquivCounit (assocCounit R' S R) S').symm ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit (R' ⊗ S) R S') ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₂ (R R' S S' : B) :
    𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') ≅
      assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₇₇ R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S R) S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₇₂_eq_HLL₁₃₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₂ cyclicShiftMirrorThetaHLL₁₃₂ cyclicShiftMirrorThetaHLSeg₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₂_eq_HLL₁₃₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₂ R R' S S' := by
  rw [thetaHLSegMirror₇₂_eq_HLL₁₃₂]

/-- `HLSeg₇₃` with `HLSeg₇₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₃₂ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₇₃_eq_HLL₁₃₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₃ cyclicShiftMirrorThetaHLL₁₃₃
  rw [thetaHLSegMirror₇₂_eq_HLL₁₃₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₇₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₇ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₇₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S R) S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₃₃_eq_HLL₁₃₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₃₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₃₃ cyclicShiftMirrorThetaHLL₁₃₄ cyclicShiftMirrorThetaHLL₁₃₂ cyclicShiftMirrorThetaHLSeg₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₃_eq_HLL₁₃₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₄ R R' S S' := by
  rw [thetaHLSegMirror₇₃_eq_HLL₁₃₃, thetaHLLMirror₁₃₃_eq_HLL₁₃₄]

/-- `HLSeg₇₄` with `HLSeg₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₁₃₄ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₇₄_eq_HLL₁₃₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₄ cyclicShiftMirrorThetaHLL₁₃₅
  rw [thetaHLSegMirror₇₃_eq_HLL₁₃₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₇₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₈ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R' S R) S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₃₅_eq_HLL₁₃₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₃₅ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₃₅ cyclicShiftMirrorThetaHLL₁₃₆ cyclicShiftMirrorThetaHLL₁₃₄ cyclicShiftMirrorThetaHLSeg₇₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₄_eq_HLL₁₃₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₆ R R' S S' := by
  rw [thetaHLSegMirror₇₄_eq_HLL₁₃₅, thetaHLLMirror₁₃₅_eq_HLL₁₃₆]

/-- `HLF₄₃` with `HLSeg₇₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₃₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (Iso.refl (assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S')) ((𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₃_eq_HLL₁₃₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₃ cyclicShiftMirrorThetaHLL₁₃₇
  rw [thetaHLSegMirror₇₄_eq_HLL₁₃₆_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₂₀ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightEquivCounit (assocCounit R' S R) S')) ≪≫ whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₂₀x (R R' S S' : B) := whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightEquivCounit (assocCounit R' S R) S'))

theorem thetaHLPairMirror₂₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₂₀ R R' S S' = cyclicShiftMirrorThetaHLPair₂₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₄₄g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₀ R R' S S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₃₇_eq_HLF₄₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₃₇ R R' S S' = cyclicShiftMirrorThetaHLF₄₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₃₇ cyclicShiftMirrorThetaHLF₄₄g cyclicShiftMirrorThetaHLL₁₃₆ cyclicShiftMirrorThetaHLPair₂₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 21. -/
def cyclicShiftMirrorThetaHLF₄₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₀x R R' S S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₄g_eq_HLF₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₄g R R' S S' = cyclicShiftMirrorThetaHLF₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₄g cyclicShiftMirrorThetaHLF₄₄
  rw [thetaHLPairMirror₂₀_eq]

theorem thetaHLFMirror₄₃_eq_HLF₄₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₃ R R' S S' = cyclicShiftMirrorThetaHLF₄₄ R R' S S' := by
  rw [thetaHLFMirror₄₃_eq_HLL₁₃₇, thetaHLLMirror₁₃₇_eq_HLF₄₄g, thetaHLFMirror₄₄g_eq_HLF₄₄]

/-- `HLD₉₄` with `HLF₄₃` replaced by `HLF₄₄`. -/
def cyclicShiftMirrorThetaHLD₉₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₄₄ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLF₃₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₉₄_eq_HLD₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₉₄ R R' S S' = cyclicShiftMirrorThetaHLD₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₉₄ cyclicShiftMirrorThetaHLD₉₅
  rw [thetaHLFMirror₄₃_eq_HLF₄₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₀ (R R' S S' : B) :
    (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≅
      𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R' S R S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ S) R S') (assocUnit R' S (R ⊗ S'))).symm) ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R' S R) S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₈ (R R' S S' : B) :
    assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≅
      𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₇₅_eq_HLL₁₃₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₅ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₅ cyclicShiftMirrorThetaHLL₁₃₈ cyclicShiftMirrorThetaHLSeg₈₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₅_eq_HLL₁₃₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₅ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₈ R R' S S' := by
  rw [thetaHLSegMirror₇₅_eq_HLL₁₃₈]

/-- `HLSeg₇₆` with `HLSeg₇₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₃₉ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₃₈ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₇₆_eq_HLL₁₃₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₁₃₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₆ cyclicShiftMirrorThetaHLL₁₃₉
  rw [thetaHLSegMirror₇₅_eq_HLL₁₃₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₁ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₀ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₀ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' S R) S').symm) (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₃₉_eq_HLL₁₄₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₃₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₃₉ cyclicShiftMirrorThetaHLL₁₄₀ cyclicShiftMirrorThetaHLL₁₃₈ cyclicShiftMirrorThetaHLSeg₈₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₆_eq_HLL₁₄₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₀ R R' S S' := by
  rw [thetaHLSegMirror₇₆_eq_HLL₁₃₉, thetaHLLMirror₁₃₉_eq_HLL₁₄₀]

/-- `HLF₄₄` with `HLSeg₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₀x R R' S S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₄₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₄_eq_HLL₁₄₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₄ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₄ cyclicShiftMirrorThetaHLL₁₄₁
  rw [thetaHLSegMirror₇₆_eq_HLL₁₄₀_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₂₁ (R R' S S' : B) := (whiskerRightEquivCounit (assocCounit R' S R) S') ≪≫ ((whiskerRightEquivCounit (assocCounit R' S R) S').symm)

theorem thetaHLPairCMirror₂₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₂₁ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₄₅g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₂₁ R R' S S') (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
