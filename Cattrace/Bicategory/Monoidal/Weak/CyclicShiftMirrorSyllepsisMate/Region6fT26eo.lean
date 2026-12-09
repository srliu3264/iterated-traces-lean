import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26en

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 9

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 11: cancel assocCounit (R' ⊗ S) S' R with step 66 (right, 1 runs)
* reduction step 12: cancel (assocUnit R' S (S' ⊗ R)).symm with step 62 (right, 1 runs)

Continued in Region6fT26ep.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₇₄_eq_HLL₇₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₇₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₇₄ cyclicShiftMirrorThetaHLL₇₅ cyclicShiftMirrorThetaHLL₇₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLDMirror₅₂_eq_HLL₇₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₂ R R' S S' = cyclicShiftMirrorThetaHLL₇₅ R R' S S' := by
  rw [thetaHLDMirror₅₂_eq_HLL₇₄, thetaHLLMirror₇₄_eq_HLL₇₅]

/-- `HLD₅₃` with `HLD₅₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₇₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₃_eq_HLL₇₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₃ R R' S S' = cyclicShiftMirrorThetaHLL₇₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₃ cyclicShiftMirrorThetaHLL₇₆
  rw [thetaHLDMirror₅₂_eq_HLL₇₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHLSeg₄₆ R R' S S') ≪⊗≫
    whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

/-- `HLD₅₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₇ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₇₆_eq_HLL₇₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₇₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₇₆ cyclicShiftMirrorThetaHLL₇₇ cyclicShiftMirrorThetaHLL₇₅ cyclicShiftMirrorThetaHLSeg₄₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLDMirror₅₃_eq_HLL₇₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₃ R R' S S' = cyclicShiftMirrorThetaHLL₇₇ R R' S S' := by
  rw [thetaHLDMirror₅₃_eq_HLL₇₆, thetaHLLMirror₇₆_eq_HLL₇₇]

/-- `HLD₅₄` with `HLD₅₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₇₇ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₄_eq_HLL₇₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₄ R R' S S' = cyclicShiftMirrorThetaHLL₇₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₄ cyclicShiftMirrorThetaHLL₇₈
  rw [thetaHLDMirror₅₃_eq_HLL₇₇_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₁₁Y (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₄₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₆ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₁₁ (R R' S S' : B) := whiskerRightIso (assocCounit (R' ⊗ S) S' R) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₁₁Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₁₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₁₁Y R R' S S') ≪≫ whiskerRightIso (assocCounit (R' ⊗ S) S' R) _

theorem thetaHLPairMirror₁₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₁ R R' S S' = cyclicShiftMirrorThetaHLPair₁₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After KYB′#2ᵐ and SL-L, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₁g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₁ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerRightIso ((cyclicShiftMirrorFrameC R R' S S').symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₇₈_eq_HLF₂₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₇₈ R R' S S' = cyclicShiftMirrorThetaHLF₂₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₇₈ cyclicShiftMirrorThetaHLF₂₁g cyclicShiftMirrorThetaHLL₇₇ cyclicShiftMirrorThetaHLSeg₃₂ cyclicShiftMirrorThetaHLPair₁₁ cyclicShiftMirrorThetaHLPair₁₁Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 11. -/
def cyclicShiftMirrorThetaHLF₂₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₁x R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerRightIso ((cyclicShiftMirrorFrameC R R' S S').symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₁g_eq_HLF₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₁g R R' S S' = cyclicShiftMirrorThetaHLF₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₁g cyclicShiftMirrorThetaHLF₂₁
  rw [thetaHLPairMirror₁₁_eq]

theorem thetaHLDMirror₅₄_eq_HLF₂₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₄ R R' S S' = cyclicShiftMirrorThetaHLF₂₁ R R' S S' := by
  rw [thetaHLDMirror₅₄_eq_HLL₇₈, thetaHLLMirror₇₈_eq_HLF₂₁g, thetaHLFMirror₂₁g_eq_HLF₂₁]

/-- `HLD₅₅` with `HLD₅₄` replaced by `HLF₂₁`. -/
def cyclicShiftMirrorThetaHLD₅₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₁ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₅_eq_HLD₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₅ R R' S S' = cyclicShiftMirrorThetaHLD₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₅ cyclicShiftMirrorThetaHLD₅₆
  rw [thetaHLDMirror₅₄_eq_HLF₂₁_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₁₁ (R R' S S' : B) := (assocCounit (R' ⊗ S) S' R) ≪≫ ((assocCounit (R' ⊗ S) S' R).symm)

theorem thetaHLPairCMirror₁₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₁₁ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₂g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₁Y R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPairC₁₁ R R' S S') (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₂₁_eq_HLF₂₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₁ R R' S S' = cyclicShiftMirrorThetaHLF₂₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₁ cyclicShiftMirrorThetaHLF₂₂g cyclicShiftMirrorThetaHLPair₁₁x cyclicShiftMirrorFrameC cyclicShiftMirrorThetaHLPairC₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 11. -/
def cyclicShiftMirrorThetaHLF₂₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₁Y R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R)) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₂g_eq_HLF₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₂g R R' S S' = cyclicShiftMirrorThetaHLF₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₂g cyclicShiftMirrorThetaHLF₂₂
  rw [thetaHLPairCMirror₁₁_eq]

theorem thetaHLFMirror₂₁_eq_HLF₂₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₁ R R' S S' = cyclicShiftMirrorThetaHLF₂₂ R R' S S' := by
  rw [thetaHLFMirror₂₁_eq_HLF₂₂g, thetaHLFMirror₂₂g_eq_HLF₂₂]

/-- `HLD₅₆` with `HLF₂₁` replaced by `HLF₂₂`. -/
def cyclicShiftMirrorThetaHLD₅₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₂ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₆_eq_HLD₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₆ R R' S S' = cyclicShiftMirrorThetaHLD₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₆ cyclicShiftMirrorThetaHLD₅₇
  rw [thetaHLFMirror₂₁_eq_HLF₂₂_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₈ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S') ≪⊗≫
    whiskerRightIso (pentagonator R' S S' R) (assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₄₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₉ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₄₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R) (whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₄₂_eq_HLL₇₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₂ R R' S S' = cyclicShiftMirrorThetaHLL₇₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₄₂ cyclicShiftMirrorThetaHLL₇₉ cyclicShiftMirrorThetaHLSeg₄₁ cyclicShiftMirrorThetaHLSeg₄₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₄₂_eq_HLL₇₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₂ R R' S S' = cyclicShiftMirrorThetaHLL₇₉ R R' S S' := by
  rw [thetaHLSegMirror₄₂_eq_HLL₇₉]

/-- `HLSeg₄₃` with `HLSeg₄₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₇₉ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₄₃_eq_HLL₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₃ R R' S S' = cyclicShiftMirrorThetaHLL₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₄₃ cyclicShiftMirrorThetaHLL₈₀
  rw [thetaHLSegMirror₄₂_eq_HLL₇₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₉ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₈ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₄₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₄₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R) (whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₈₀_eq_HLL₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₈₀ R R' S S' = cyclicShiftMirrorThetaHLL₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₈₀ cyclicShiftMirrorThetaHLL₈₁ cyclicShiftMirrorThetaHLL₇₉ cyclicShiftMirrorThetaHLSeg₄₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₄₃_eq_HLL₈₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₃ R R' S S' = cyclicShiftMirrorThetaHLL₈₁ R R' S S' := by
  rw [thetaHLSegMirror₄₃_eq_HLL₈₀, thetaHLLMirror₈₀_eq_HLL₈₁]

/-- `HLSeg₄₅` with `HLSeg₄₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₂ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₈₁ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₄₅_eq_HLL₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₅ R R' S S' = cyclicShiftMirrorThetaHLL₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₄₅ cyclicShiftMirrorThetaHLL₈₂
  rw [thetaHLSegMirror₄₃_eq_HLL₈₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₉ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₄₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₃ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₀ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R) (whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₈₂_eq_HLL₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₈₂ cyclicShiftMirrorThetaHLL₈₃ cyclicShiftMirrorThetaHLL₈₁ cyclicShiftMirrorThetaHLSeg₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₄₅_eq_HLL₈₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₅ R R' S S' = cyclicShiftMirrorThetaHLL₈₃ R R' S S' := by
  rw [thetaHLSegMirror₄₅_eq_HLL₈₂, thetaHLLMirror₈₂_eq_HLL₈₃]

/-- `HLF₂₂` with `HLSeg₄₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLL₈₃ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₁Y R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R)) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₂_eq_HLL₈₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₂ R R' S S' = cyclicShiftMirrorThetaHLL₈₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₂ cyclicShiftMirrorThetaHLL₈₄
  rw [thetaHLSegMirror₄₅_eq_HLL₈₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₁ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso ((assocInvNat (𝟙 R') (braid S R) (𝟙 S')).symm) (assoc R' (R ⊗ S) S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (assocCounit R' (R ⊗ S) S') ≪⊗≫
    whiskerRightIso ((tensorIdLeft R' S (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₅ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₁ R R' S S' ≪⊗≫
    whiskerRightIso ((vmate (assocUnit R' S (S' ⊗ R)).symm (assocCounit R' S (R ⊗ S')).symm (assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₆_eq_HLL₈₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₆ R R' S S' = cyclicShiftMirrorThetaHLL₈₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₆ cyclicShiftMirrorThetaHLL₈₅ cyclicShiftMirrorThetaHLSeg₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₆_eq_HLL₈₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₆ R R' S S' = cyclicShiftMirrorThetaHLL₈₅ R R' S S' := by
  rw [thetaHLSegMirror₆_eq_HLL₈₅]

/-- `HLPair₁₁Y` with `HLSeg₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₆ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₄₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₈₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₁₁Y_eq_HLL₈₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₁Y R R' S S' = cyclicShiftMirrorThetaHLL₈₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₁₁Y cyclicShiftMirrorThetaHLL₈₆
  rw [thetaHLSegMirror₆_eq_HLL₈₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₂ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₄₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

/-- `HLPair₁₁Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₇ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₂ R R' S S' ≪⊗≫
    whiskerRightIso ((vmate (assocUnit R' S (S' ⊗ R)).symm (assocCounit R' S (R ⊗ S')).symm (assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₈₆_eq_HLL₈₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₈₆ R R' S S' = cyclicShiftMirrorThetaHLL₈₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₈₆ cyclicShiftMirrorThetaHLL₈₇ cyclicShiftMirrorThetaHLL₈₅ cyclicShiftMirrorThetaHLSeg₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPairMirror₁₁Y_eq_HLL₈₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₁Y R R' S S' = cyclicShiftMirrorThetaHLL₈₇ R R' S S' := by
  rw [thetaHLPairMirror₁₁Y_eq_HLL₈₆, thetaHLLMirror₈₆_eq_HLL₈₇]

/-- `HLF₂₂` with `HLPair₁₁Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLL₈₃ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLL₈₇ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R)) (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₈₄_eq_HLL₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₈₄ R R' S S' = cyclicShiftMirrorThetaHLL₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₈₄ cyclicShiftMirrorThetaHLL₈₈
  rw [thetaHLPairMirror₁₁Y_eq_HLL₈₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₁₂ (R R' S S' : B) := whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₅₂ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₁₂x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₅₂ R R' S S') ≪≫ whiskerRightIso ((assocUnit R' S (S' ⊗ R)).symm) _

theorem thetaHLPairMirror₁₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₂ R R' S S' = cyclicShiftMirrorThetaHLPair₁₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After KYB′#2ᵐ and SL-L, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₃g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₂ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso ((vmate (assocUnit R' S (S' ⊗ R)).symm (assocCounit R' S (R ⊗ S')).symm (assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₈₈_eq_HLF₂₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₈₈ R R' S S' = cyclicShiftMirrorThetaHLF₂₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₈₈ cyclicShiftMirrorThetaHLF₂₃g cyclicShiftMirrorThetaHLL₈₃ cyclicShiftMirrorThetaHLL₈₇ cyclicShiftMirrorThetaHLPair₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 12. -/
def cyclicShiftMirrorThetaHLF₂₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₂x R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso ((vmate (assocUnit R' S (S' ⊗ R)).symm (assocCounit R' S (R ⊗ S')).symm (assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm).symm) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₃g_eq_HLF₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₃g R R' S S' = cyclicShiftMirrorThetaHLF₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₃g cyclicShiftMirrorThetaHLF₂₃
  rw [thetaHLPairMirror₁₂_eq]

theorem thetaHLFMirror₂₂_eq_HLF₂₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₂ R R' S S' = cyclicShiftMirrorThetaHLF₂₃ R R' S S' := by
  rw [thetaHLFMirror₂₂_eq_HLL₈₄, thetaHLLMirror₈₄_eq_HLL₈₈, thetaHLLMirror₈₈_eq_HLF₂₃g, thetaHLFMirror₂₃g_eq_HLF₂₃]

/-- `HLD₅₇` with `HLF₂₂` replaced by `HLF₂₃`. -/
def cyclicShiftMirrorThetaHLD₅₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₃ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₇_eq_HLD₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₇ R R' S S' = cyclicShiftMirrorThetaHLD₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₇ cyclicShiftMirrorThetaHLD₅₈
  rw [thetaHLFMirror₂₂_eq_HLF₂₃_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₁₂ (R R' S S' : B) := ((assocUnit R' S (S' ⊗ R)).symm) ≪≫ (assocUnit R' S (S' ⊗ R))

theorem thetaHLPairCMirror₁₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₁₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₄g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₂ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₁₂ R R' S S') (((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) (whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
