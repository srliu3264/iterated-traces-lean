import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fb

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 23

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 4: exchange blocks [25,29) and [29,37) (L) to enable a cancellation
* reduction step 5: cancel whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S') with step 33 (right, 0 runs)
* reduction step 6: cancel tensorIdLeft R R' (braid S' S) with step 32 (right, 1 runs)
* reduction step 7: cancel (assocUnit R R' (S' ⊗ S)).symm with step 31 (right, 1 runs)

Continued in Region6fT26fd.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₇₄_eq_HLL₂₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₄ cyclicShiftMirrorThetaHLL₂₁₄ cyclicShiftMirrorThetaHLSeg₁₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₇₄_eq_HLL₂₁₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₄ R R' S S' := by
  rw [thetaHLFMirror₇₄_eq_HLL₂₁₄]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₃₆X (R R' S S' : B) :
    𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅
      (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₂₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₆ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₃₆X R R' S S') ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLB₃ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLB₃ R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₃₆X R R' S S')

theorem thetaHLPairMirror₃₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₆ R R' S S' = cyclicShiftMirrorThetaHLPair₃₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FNᵐ and SL-L, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₇₅g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₂₈_eq_HLF₇₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₈ R R' S S' = cyclicShiftMirrorThetaHLF₇₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₂₈ cyclicShiftMirrorThetaHLF₇₅g cyclicShiftMirrorThetaHLSeg₁₂₅ cyclicShiftMirrorThetaHLPair₃₆ cyclicShiftMirrorThetaHLPair₃₆X cyclicShiftMirrorThetaHLSeg₁₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 4. -/
def cyclicShiftMirrorThetaHLF₇₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₆x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₇₅g_eq_HLF₇₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₅g R R' S S' = cyclicShiftMirrorThetaHLF₇₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₅g cyclicShiftMirrorThetaHLF₇₅
  rw [thetaHLPairMirror₃₆_eq]

theorem thetaHLSegMirror₁₂₈_eq_HLF₇₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₈ R R' S S' = cyclicShiftMirrorThetaHLF₇₅ R R' S S' := by
  rw [thetaHLSegMirror₁₂₈_eq_HLF₇₅g, thetaHLFMirror₇₅g_eq_HLF₇₅]

/-- `HLL₂₁₄` with `HLSeg₁₂₈` replaced by `HLF₇₅`. -/
def cyclicShiftMirrorThetaHLD₁₂₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLF₇₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₂₁₄_eq_HLD₁₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₁₄ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₁₄ cyclicShiftMirrorThetaHLD₁₂₁
  rw [thetaHLSegMirror₁₂₈_eq_HLF₇₅_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₃₃ (R R' S S' : B) := (whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S')) ≪≫ ((whiskerLeftEquivCounit (R ⊗ R') (syllepsis S S')).symm)

theorem thetaHLPairCMirror₃₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₃₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₇₆g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((braidInterchange R' S R S').symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHLPairC₃₃ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ((tensorIdLeft R R' (braid S' S)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₇₅_eq_HLF₇₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₅ R R' S S' = cyclicShiftMirrorThetaHLF₇₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₅ cyclicShiftMirrorThetaHLF₇₆g cyclicShiftMirrorThetaHLPair₃₆x cyclicShiftMirrorThetaHLB₃ cyclicShiftMirrorThetaHLPair₃₆X cyclicShiftMirrorThetaHLSeg₁₂₅ cyclicShiftMirrorThetaHLPairC₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 5. -/
def cyclicShiftMirrorThetaHLF₇₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((braidInterchange R' S R S').symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl ((𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) ((tensorIdLeft R R' (braid S' S)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₇₆g_eq_HLF₇₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₆g R R' S S' = cyclicShiftMirrorThetaHLF₇₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₆g cyclicShiftMirrorThetaHLF₇₆
  rw [thetaHLPairCMirror₃₃_eq]

theorem thetaHLFMirror₇₅_eq_HLF₇₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₅ R R' S S' = cyclicShiftMirrorThetaHLF₇₆ R R' S S' := by
  rw [thetaHLFMirror₇₅_eq_HLF₇₆g, thetaHLFMirror₇₆g_eq_HLF₇₆]

/-- `HLD₁₂₁` with `HLF₇₅` replaced by `HLF₇₆`. -/
def cyclicShiftMirrorThetaHLD₁₂₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLF₇₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₁_eq_HLD₁₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₁ cyclicShiftMirrorThetaHLD₁₂₂
  rw [thetaHLFMirror₇₅_eq_HLF₇₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₂₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((braidInterchange R' S R S').symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₀ (R R' S S' : B) :
    (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅
      assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    (tensorIdLeft R R' (braid S' S)).symm ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₃Y R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLF₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₁₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₂₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLSeg₁₃₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₇₆_eq_HLL₂₁₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₆ cyclicShiftMirrorThetaHLL₂₁₅ cyclicShiftMirrorThetaHLSeg₁₂₉ cyclicShiftMirrorThetaHLSeg₁₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₇₆_eq_HLL₂₁₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₅ R R' S S' := by
  rw [thetaHLFMirror₇₆_eq_HLL₂₁₅]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₁ (R R' S S' : B) :
    assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₁₆ (R R' S S' : B) :
    assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₁ R R' S S' ≪⊗≫
    tensorIdLeft R R' (braid S' S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₁₈_eq_HLL₂₁₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₁₈ cyclicShiftMirrorThetaHLL₂₁₆ cyclicShiftMirrorThetaHLSeg₁₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₁₈_eq_HLL₂₁₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₁₈ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₆ R R' S S' := by
  rw [thetaHLSegMirror₁₁₈_eq_HLL₂₁₆]

/-- `HLSeg₁₂₉` with `HLSeg₁₁₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₁₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLL₂₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((braidInterchange R' S R S').symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₂₉_eq_HLL₂₁₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₂₉ cyclicShiftMirrorThetaHLL₂₁₇
  rw [thetaHLSegMirror₁₁₈_eq_HLL₂₁₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₃₇Y (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₂Y R R' S S') ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ((braidInterchange R' S R S').symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₇ (R R' S S' : B) := whiskerLeftIso _ (tensorIdLeft R R' (braid S' S)) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₇x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') _ ≪≫ whiskerLeftIso _ (tensorIdLeft R R' (braid S' S))

theorem thetaHLPairMirror₃₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₇ R R' S S' = cyclicShiftMirrorThetaHLPair₃₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FNᵐ and SL-L, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₇₇g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₃₁ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₁₇_eq_HLF₇₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₁₇ R R' S S' = cyclicShiftMirrorThetaHLF₇₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₁₇ cyclicShiftMirrorThetaHLF₇₇g cyclicShiftMirrorThetaHLL₂₁₆ cyclicShiftMirrorThetaHLPair₃₇ cyclicShiftMirrorThetaHLPair₃₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 6. -/
def cyclicShiftMirrorThetaHLF₇₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₃₁ R R' S S') ≪⊗≫
    cyclicShiftMirrorThetaHLPair₃₇x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₇₇g_eq_HLF₇₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₇g R R' S S' = cyclicShiftMirrorThetaHLF₇₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₇g cyclicShiftMirrorThetaHLF₇₇
  rw [thetaHLPairMirror₃₇_eq]

theorem thetaHLSegMirror₁₂₉_eq_HLF₇₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₂₉ R R' S S' = cyclicShiftMirrorThetaHLF₇₇ R R' S S' := by
  rw [thetaHLSegMirror₁₂₉_eq_HLL₂₁₇, thetaHLLMirror₂₁₇_eq_HLF₇₇g, thetaHLFMirror₇₇g_eq_HLF₇₇]

/-- `HLL₂₁₅` with `HLSeg₁₂₉` replaced by `HLF₇₇`. -/
def cyclicShiftMirrorThetaHLD₁₂₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₇₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLSeg₁₃₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₂₁₅_eq_HLD₁₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₁₅ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₁₅ cyclicShiftMirrorThetaHLD₁₂₃
  rw [thetaHLSegMirror₁₂₉_eq_HLF₇₇_d]

theorem thetaHLFMirror₇₆_eq_HLD₁₂₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₃ R R' S S' := by
  rw [thetaHLFMirror₇₆_eq_HLL₂₁₅_cut, thetaHLLMirror₂₁₅_eq_HLD₁₂₃]

/-- `HLD₁₂₂` with `HLF₇₆` replaced by `HLD₁₂₃`. -/
def cyclicShiftMirrorThetaHLD₁₂₄ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLD₁₂₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₂_eq_HLD₁₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₂ cyclicShiftMirrorThetaHLD₁₂₄
  rw [thetaHLFMirror₇₆_eq_HLD₁₂₃_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₂ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₃₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- `HLF₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₁₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (tensorIdLeft R R' (braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₇₇_eq_HLL₂₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₇ cyclicShiftMirrorThetaHLL₂₁₈ cyclicShiftMirrorThetaHLPair₃₇x cyclicShiftMirrorThetaHLSeg₁₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₇₇_eq_HLL₂₁₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₈ R R' S S' := by
  rw [thetaHLFMirror₇₇_eq_HLL₂₁₈]

/-- `HLD₁₂₃` with `HLF₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₁₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₂₁₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLSeg₁₃₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₃_eq_HLL₂₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₃ R R' S S' = cyclicShiftMirrorThetaHLL₂₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₃ cyclicShiftMirrorThetaHLL₂₁₉
  rw [thetaHLFMirror₇₇_eq_HLL₂₁₈_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₃₄ (R R' S S' : B) := (tensorIdLeft R R' (braid S' S)) ≪≫ ((tensorIdLeft R R' (braid S' S)).symm)

theorem thetaHLPairCMirror₃₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₃₄ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₇₈g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPairC₃₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₁₉_eq_HLF₇₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₇₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₁₉ cyclicShiftMirrorThetaHLF₇₈g cyclicShiftMirrorThetaHLL₂₁₈ cyclicShiftMirrorThetaHLSeg₁₃₀ cyclicShiftMirrorThetaHLPairC₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 6. -/
def cyclicShiftMirrorThetaHLF₇₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (Iso.refl (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₇₈g_eq_HLF₇₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₈g R R' S S' = cyclicShiftMirrorThetaHLF₇₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₈g cyclicShiftMirrorThetaHLF₇₈
  rw [thetaHLPairCMirror₃₄_eq]

theorem thetaHLDMirror₁₂₃_eq_HLF₇₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₃ R R' S S' = cyclicShiftMirrorThetaHLF₇₈ R R' S S' := by
  rw [thetaHLDMirror₁₂₃_eq_HLL₂₁₉, thetaHLLMirror₂₁₉_eq_HLF₇₈g, thetaHLFMirror₇₈g_eq_HLF₇₈]

/-- `HLD₁₂₄` with `HLD₁₂₃` replaced by `HLF₇₈`. -/
def cyclicShiftMirrorThetaHLD₁₂₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLF₇₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₄_eq_HLD₁₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₄ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₄ cyclicShiftMirrorThetaHLD₁₂₅
  rw [thetaHLDMirror₁₂₃_eq_HLF₇₈_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₃₈ (R R' S S' : B) := whiskerLeftIso _ ((assocUnit R R' (S' ⊗ S)).symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₃₈x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocUnit R R' (S' ⊗ S)).symm)

theorem thetaHLPairMirror₃₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₃₈ R R' S S' = cyclicShiftMirrorThetaHLPair₃₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FNᵐ and SL-L, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₇₉g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₈ R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₃₂_eq_HLF₇₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₂ R R' S S' = cyclicShiftMirrorThetaHLF₇₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₃₂ cyclicShiftMirrorThetaHLF₇₉g cyclicShiftMirrorThetaHLSeg₁₃₁ cyclicShiftMirrorThetaHLPair₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 7. -/
def cyclicShiftMirrorThetaHLF₇₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₈x R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₇₉g_eq_HLF₇₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₉g R R' S S' = cyclicShiftMirrorThetaHLF₇₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₉g cyclicShiftMirrorThetaHLF₇₉
  rw [thetaHLPairMirror₃₈_eq]

theorem thetaHLSegMirror₁₃₂_eq_HLF₇₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₃₂ R R' S S' = cyclicShiftMirrorThetaHLF₇₉ R R' S S' := by
  rw [thetaHLSegMirror₁₃₂_eq_HLF₇₉g, thetaHLFMirror₇₉g_eq_HLF₇₉]

/-- `HLF₇₈` with `HLSeg₁₃₂` replaced by `HLF₇₉`. -/
def cyclicShiftMirrorThetaHLD₁₂₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (Iso.refl (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (cyclicShiftMirrorThetaHLPair₃₃Y R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₇₈_eq_HLD₁₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₇₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₇₈ cyclicShiftMirrorThetaHLD₁₂₆
  rw [thetaHLSegMirror₁₃₂_eq_HLF₇₉_d]

/-- `HLD₁₂₅` with `HLF₇₈` replaced by `HLD₁₂₆`. -/
def cyclicShiftMirrorThetaHLD₁₂₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₀₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (cyclicShiftMirrorThetaHLD₁₂₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₂₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₂₅_eq_HLD₁₂₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₂₅ R R' S S' = cyclicShiftMirrorThetaHLD₁₂₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₂₅ cyclicShiftMirrorThetaHLD₁₂₇
  rw [thetaHLFMirror₇₈_eq_HLD₁₂₆]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₃₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₃₇Y R R' S S') (assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- `HLF₇₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₂₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₃₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
