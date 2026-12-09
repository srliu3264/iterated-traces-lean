import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26et

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 15

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 21: cancel whiskerRightEquivCounit (assocCounit R' S R) S' with step 42 (right, 1 runs)
* reduction step 22: cancel (pentagonator R' S R S').symm with step 41 (right, 1 runs)
* reduction step 23: cancel assocUnit R' S (R ⊗ S') with step 40 (right, 1 runs)

Continued in Region6fT26ev.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₄₁_eq_HLF₄₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₄₁ R R' S S' = cyclicShiftMirrorThetaHLF₄₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₄₁ cyclicShiftMirrorThetaHLF₄₅g cyclicShiftMirrorThetaHLPair₂₀x cyclicShiftMirrorThetaHLL₁₄₀ cyclicShiftMirrorThetaHLPairC₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 21. -/
def cyclicShiftMirrorThetaHLF₄₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₇₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (Iso.refl ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₅g_eq_HLF₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₅g R R' S S' = cyclicShiftMirrorThetaHLF₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₅g cyclicShiftMirrorThetaHLF₄₅
  rw [thetaHLPairCMirror₂₁_eq]

theorem thetaHLFMirror₄₄_eq_HLF₄₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₄ R R' S S' = cyclicShiftMirrorThetaHLF₄₅ R R' S S' := by
  rw [thetaHLFMirror₄₄_eq_HLL₁₄₁, thetaHLLMirror₁₄₁_eq_HLF₄₅g, thetaHLFMirror₄₅g_eq_HLF₄₅]

/-- `HLD₉₅` with `HLF₄₄` replaced by `HLF₄₅`. -/
def cyclicShiftMirrorThetaHLD₉₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₄₅ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLF₃₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₉₅_eq_HLD₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₉₅ R R' S S' = cyclicShiftMirrorThetaHLD₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₉₅ cyclicShiftMirrorThetaHLD₉₆
  rw [thetaHLFMirror₄₄_eq_HLF₄₅_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₂ (R R' S S' : B) :
    𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') ≅
      (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    (whiskerRightEquivCounit (assocCounit R' S R) S').symm ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit (R' ⊗ S) R S') ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₂ (R R' S S' : B) :
    𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') ≅
      (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₇₇_eq_HLL₁₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₇ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₇ cyclicShiftMirrorThetaHLL₁₄₂ cyclicShiftMirrorThetaHLSeg₈₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₇_eq_HLL₁₄₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₇ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₂ R R' S S' := by
  rw [thetaHLSegMirror₇₇_eq_HLL₁₄₂]

/-- `HLSeg₇₈` with `HLSeg₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₄₂ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₇₈_eq_HLL₁₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₈ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₈ cyclicShiftMirrorThetaHLL₁₄₃
  rw [thetaHLSegMirror₇₇_eq_HLL₁₄₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₂ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₃ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₄₃_eq_HLL₁₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₄₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₄₃ cyclicShiftMirrorThetaHLL₁₄₄ cyclicShiftMirrorThetaHLL₁₄₂ cyclicShiftMirrorThetaHLSeg₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₈_eq_HLL₁₄₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₈ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₄ R R' S S' := by
  rw [thetaHLSegMirror₇₈_eq_HLL₁₄₃, thetaHLLMirror₁₄₃_eq_HLL₁₄₄]

/-- `HLSeg₇₉` with `HLSeg₇₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₁₄₄ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₇₉_eq_HLL₁₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₇₉ cyclicShiftMirrorThetaHLL₁₄₅
  rw [thetaHLSegMirror₇₈_eq_HLL₁₄₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₃ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₄ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' S R S').symm) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₄₅_eq_HLL₁₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₄₅ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₄₅ cyclicShiftMirrorThetaHLL₁₄₆ cyclicShiftMirrorThetaHLL₁₄₄ cyclicShiftMirrorThetaHLSeg₈₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₇₉_eq_HLL₁₄₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₇₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₆ R R' S S' := by
  rw [thetaHLSegMirror₇₉_eq_HLL₁₄₅, thetaHLLMirror₁₄₅_eq_HLL₁₄₆]

/-- `HLF₄₅` with `HLSeg₇₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₄₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S') (whiskerRightIso (Iso.refl ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) (assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₅_eq_HLL₁₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₅ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₅ cyclicShiftMirrorThetaHLL₁₄₇
  rw [thetaHLSegMirror₇₉_eq_HLL₁₄₆_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₂₁ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) ((pentagonator R' S R S').symm)) ≪≫ whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₂₁x (R R' S S' : B) := whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) ((pentagonator R' S R S').symm))

theorem thetaHLPairMirror₂₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₂₁ R R' S S' = cyclicShiftMirrorThetaHLPair₂₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₄₆g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₁ R R' S S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₄₇_eq_HLF₄₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₄₇ R R' S S' = cyclicShiftMirrorThetaHLF₄₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₄₇ cyclicShiftMirrorThetaHLF₄₆g cyclicShiftMirrorThetaHLL₁₄₆ cyclicShiftMirrorThetaHLPair₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 22. -/
def cyclicShiftMirrorThetaHLF₄₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₁x R R' S S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₆g_eq_HLF₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₆g R R' S S' = cyclicShiftMirrorThetaHLF₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₆g cyclicShiftMirrorThetaHLF₄₆
  rw [thetaHLPairMirror₂₁_eq]

theorem thetaHLFMirror₄₅_eq_HLF₄₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₅ R R' S S' = cyclicShiftMirrorThetaHLF₄₆ R R' S S' := by
  rw [thetaHLFMirror₄₅_eq_HLL₁₄₇, thetaHLLMirror₁₄₇_eq_HLF₄₆g, thetaHLFMirror₄₆g_eq_HLF₄₆]

/-- `HLD₉₆` with `HLF₄₅` replaced by `HLF₄₆`. -/
def cyclicShiftMirrorThetaHLD₉₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₄₆ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLF₃₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₉₆_eq_HLD₉₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₉₆ R R' S S' = cyclicShiftMirrorThetaHLD₉₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₉₆ cyclicShiftMirrorThetaHLD₉₇
  rw [thetaHLFMirror₄₅_eq_HLF₄₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₅ (R R' S S' : B) :
    (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≅
      𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ S) R S') (assocUnit R' S (R ⊗ S'))).symm) ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R' S R) S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₈₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₈ (R R' S S' : B) :
    (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≅
      𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R' S R S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₈₀_eq_HLL₁₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₀ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₈₀ cyclicShiftMirrorThetaHLL₁₄₈ cyclicShiftMirrorThetaHLSeg₈₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₈₀_eq_HLL₁₄₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₀ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₈ R R' S S' := by
  rw [thetaHLSegMirror₈₀_eq_HLL₁₄₈]

/-- `HLSeg₈₁` with `HLSeg₈₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₄₉ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₄₈ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₈₁_eq_HLL₁₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₁ R R' S S' = cyclicShiftMirrorThetaHLL₁₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₈₁ cyclicShiftMirrorThetaHLL₁₄₉
  rw [thetaHLSegMirror₈₀_eq_HLL₁₄₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₆ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₅ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLSeg₈₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₅₀ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ assoc R' (S ⊗ R) S' ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R' S R S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₄₉_eq_HLL₁₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₄₉ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₄₉ cyclicShiftMirrorThetaHLL₁₅₀ cyclicShiftMirrorThetaHLL₁₄₈ cyclicShiftMirrorThetaHLSeg₈₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₈₁_eq_HLL₁₅₀_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₁ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₀ R R' S S' := by
  rw [thetaHLSegMirror₈₁_eq_HLL₁₄₉, thetaHLLMirror₁₄₉_eq_HLL₁₅₀]

/-- `HLF₄₆` with `HLSeg₈₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₅₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₂₁x R R' S S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₅₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₆_eq_HLL₁₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₆ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₆ cyclicShiftMirrorThetaHLL₁₅₁
  rw [thetaHLSegMirror₈₁_eq_HLL₁₅₀_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₂₂ (R R' S S' : B) := ((pentagonator R' S R S').symm) ≪≫ (pentagonator R' S R S')

theorem thetaHLPairCMirror₂₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₂₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₄₇g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₂₂ R R' S S') (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₅₁_eq_HLF₄₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₅₁ R R' S S' = cyclicShiftMirrorThetaHLF₄₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₅₁ cyclicShiftMirrorThetaHLF₄₇g cyclicShiftMirrorThetaHLPair₂₁x cyclicShiftMirrorThetaHLL₁₅₀ cyclicShiftMirrorThetaHLPairC₂₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 22. -/
def cyclicShiftMirrorThetaHLF₄₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso ((assocCounit R' S (R ⊗ S')).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (Iso.refl (assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S'))) (assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ assocInv R' S (R ⊗ S') ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₄₇g_eq_HLF₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₇g R R' S S' = cyclicShiftMirrorThetaHLF₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₄₇g cyclicShiftMirrorThetaHLF₄₇
  rw [thetaHLPairCMirror₂₂_eq]

theorem thetaHLFMirror₄₆_eq_HLF₄₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₄₆ R R' S S' = cyclicShiftMirrorThetaHLF₄₇ R R' S S' := by
  rw [thetaHLFMirror₄₆_eq_HLL₁₅₁, thetaHLLMirror₁₅₁_eq_HLF₄₇g, thetaHLFMirror₄₇g_eq_HLF₄₇]

/-- `HLD₉₇` with `HLF₄₆` replaced by `HLF₄₇`. -/
def cyclicShiftMirrorThetaHLD₉₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₄₇ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLF₃₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₉₇_eq_HLD₉₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₉₇ R R' S S' = cyclicShiftMirrorThetaHLD₉₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₉₇ cyclicShiftMirrorThetaHLD₉₈
  rw [thetaHLFMirror₄₆_eq_HLF₄₇_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₇ (R R' S S' : B) :
    𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') ≅
      (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    (whiskerRightEquivCounit (assocCounit R' S R) S').symm ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit (R' ⊗ S) R S') ((assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₅₂ (R R' S S' : B) :
    𝟙 ((R' ⊗ (S ⊗ R)) ⊗ S') ≅
      (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₈₂_eq_HLL₁₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₈₂ cyclicShiftMirrorThetaHLL₁₅₂ cyclicShiftMirrorThetaHLSeg₈₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₈₂_eq_HLL₁₅₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₂ R R' S S' := by
  rw [thetaHLSegMirror₈₂_eq_HLL₁₅₂]

/-- `HLSeg₈₃` with `HLSeg₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₅₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₅₂ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₈₃_eq_HLL₁₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₈₃ cyclicShiftMirrorThetaHLL₁₅₃
  rw [thetaHLSegMirror₈₂_eq_HLL₁₅₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₈₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    assocInvNat (𝟙 R') (braid S R) (𝟙 S') ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S') (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₈₇ R R' S S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₈₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₅₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₈₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S') (whiskerRightIso (assocUnit R' S (R ⊗ S')) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₅₃_eq_HLL₁₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₅₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₅₃ cyclicShiftMirrorThetaHLL₁₅₄ cyclicShiftMirrorThetaHLL₁₅₂ cyclicShiftMirrorThetaHLSeg₈₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₈₃_eq_HLL₁₅₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₃ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₄ R R' S S' := by
  rw [thetaHLSegMirror₈₃_eq_HLL₁₅₃, thetaHLLMirror₁₅₃_eq_HLL₁₅₄]

/-- `HLSeg₈₄` with `HLSeg₈₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₅₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' (S ⊗ R) S' ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ S) R S' ≫ assoc R' S (R ⊗ S') ≫ assocInv R' S (R ⊗ S') ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₁₅₄ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₈₄_eq_HLL₁₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₈₄ R R' S S' = cyclicShiftMirrorThetaHLL₁₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₈₄ cyclicShiftMirrorThetaHLL₁₅₅
  rw [thetaHLSegMirror₈₃_eq_HLL₁₅₄_cut]

end BraidedMonoidalBicategory
end Cattrace
