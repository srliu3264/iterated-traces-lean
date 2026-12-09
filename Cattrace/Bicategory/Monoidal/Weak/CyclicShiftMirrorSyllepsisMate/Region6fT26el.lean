import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26ek

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 6

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 5: cancel assocInvNat (braid R' R) (𝟙 S) (𝟙 S') with step 61 (right, 1 runs)
* reduction step 6: cancel (assocCounit (R ⊗ R') S S').symm with step 61 (right, 1 runs)

Continued in Region6fT26em.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₈_eq_HLL₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈ R R' S S' = cyclicShiftMirrorThetaHLL₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₈ cyclicShiftMirrorThetaHLL₄₆ cyclicShiftMirrorThetaHLSeg₃₁ cyclicShiftMirrorThetaHLSeg₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₈_eq_HLL₄₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈ R R' S S' = cyclicShiftMirrorThetaHLL₄₆ R R' S S' := by
  rw [thetaHLFMirror₈_eq_HLL₄₆]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₃ (R R' S S' : B) :
    (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid R' R) S S').symm) (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₄₇ (R R' S S' : B) :
    (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₃₃ R R' S S' ≪⊗≫
    whiskerRightIso (assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) (assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₉_eq_HLL₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₉ R R' S S' = cyclicShiftMirrorThetaHLL₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₉ cyclicShiftMirrorThetaHLL₄₇ cyclicShiftMirrorThetaHLSeg₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₉_eq_HLL₄₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₉ R R' S S' = cyclicShiftMirrorThetaHLL₄₇ R R' S S' := by
  rw [thetaHLSegMirror₁₉_eq_HLL₄₇]

/-- `HLSeg₂₈` with `HLSeg₁₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₄₈ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLL₄₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₇ R R' S S') (assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₂₈_eq_HLL₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₂₈ R R' S S' = cyclicShiftMirrorThetaHLL₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₂₈ cyclicShiftMirrorThetaHLL₄₈
  rw [thetaHLSegMirror₁₉_eq_HLL₄₇_cut]

/-- `HLSeg₂₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₄₉ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₇ R R' S S') (assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₄₈_eq_HLL₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₄₈ R R' S S' = cyclicShiftMirrorThetaHLL₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₄₈ cyclicShiftMirrorThetaHLL₄₉ cyclicShiftMirrorThetaHLL₄₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₂₈_eq_HLL₄₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₂₈ R R' S S' = cyclicShiftMirrorThetaHLL₄₉ R R' S S' := by
  rw [thetaHLSegMirror₂₈_eq_HLL₄₈, thetaHLLMirror₄₈_eq_HLL₄₉]

/-- `HLSeg₃₁` with `HLSeg₂₈` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHLL₄₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₃₁_eq_HLL₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₁ R R' S S' = cyclicShiftMirrorThetaHLL₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₃₁ cyclicShiftMirrorThetaHLL₅₀
  rw [thetaHLSegMirror₂₈_eq_HLL₄₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≅
      assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') (assocUnit R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R' R S S').symm) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S) S') (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S')))) (assocInv R' R (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')).symm) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (assocCounit (R ⊗ R') S S') ≪⊗≫
    whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₃₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₄ R R' S S') (assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₃₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₃₀_eq_HLL₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₀ R R' S S' = cyclicShiftMirrorThetaHLL₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₃₀ cyclicShiftMirrorThetaHLL₅₁ cyclicShiftMirrorThetaHLSeg₃₄ cyclicShiftMirrorThetaHLSeg₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₃₀_eq_HLL₅₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₀ R R' S S' = cyclicShiftMirrorThetaHLL₅₁ R R' S S' := by
  rw [thetaHLSegMirror₃₀_eq_HLL₅₁]

/-- `HLSeg₃₁` with `HLSeg₃₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHLL₄₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S' ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLL₅₁ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₅₀_eq_HLL₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₅₀ R R' S S' = cyclicShiftMirrorThetaHLL₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₅₀ cyclicShiftMirrorThetaHLL₅₂
  rw [thetaHLSegMirror₃₀_eq_HLL₅₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₅Y (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (cyclicShiftMirrorThetaHLSeg₂₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ assoc (R' ⊗ R) S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (cyclicShiftMirrorThetaHLSeg₃₄ R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅ (R R' S S' : B) := whiskerLeftIso _ (assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') _ ≪≫ whiskerLeftIso _ (assocInvNat (braid R' R) (𝟙 S) (𝟙 S'))

theorem thetaHLPairMirror₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅ R R' S S' = cyclicShiftMirrorThetaHLPair₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₉g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅ R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₅₂_eq_HLF₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₅₂ R R' S S' = cyclicShiftMirrorThetaHLF₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₅₂ cyclicShiftMirrorThetaHLF₉g cyclicShiftMirrorThetaHLL₄₉ cyclicShiftMirrorThetaHLL₅₁ cyclicShiftMirrorThetaHLPair₅ cyclicShiftMirrorThetaHLPair₅Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 5. -/
def cyclicShiftMirrorThetaHLF₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅x R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₉g_eq_HLF₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₉g R R' S S' = cyclicShiftMirrorThetaHLF₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₉g cyclicShiftMirrorThetaHLF₉
  rw [thetaHLPairMirror₅_eq]

theorem thetaHLSegMirror₃₁_eq_HLF₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₁ R R' S S' = cyclicShiftMirrorThetaHLF₉ R R' S S' := by
  rw [thetaHLSegMirror₃₁_eq_HLL₅₀, thetaHLLMirror₅₀_eq_HLL₅₂, thetaHLLMirror₅₂_eq_HLF₉g, thetaHLFMirror₉g_eq_HLF₉]

/-- `HLL₄₆` with `HLSeg₃₁` replaced by `HLF₉`. -/
def cyclicShiftMirrorThetaHLD₁₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₉ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₄₆_eq_HLD₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₄₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₄₆ cyclicShiftMirrorThetaHLD₁₈
  rw [thetaHLSegMirror₃₁_eq_HLF₉_d]

theorem thetaHLFMirror₈_eq_HLD₁₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₈ R R' S S' := by
  rw [thetaHLFMirror₈_eq_HLL₄₆_cut, thetaHLLMirror₄₆_eq_HLD₁₈]

/-- `HLD₁₇` with `HLF₈` replaced by `HLD₁₈`. -/
def cyclicShiftMirrorThetaHLD₁₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₁₈ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇_eq_HLD₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇ cyclicShiftMirrorThetaHLD₁₉
  rw [thetaHLFMirror₈_eq_HLD₁₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (tensorIdRight (braid R' R) S S') (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (assocCounit (R ⊗ R') S S') ≪⊗≫
    whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₃₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ assocInv (R' ⊗ R) S S' ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S) (𝟙 S')).symm) (assoc (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₃₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₃₅_eq_HLL₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₅ R R' S S' = cyclicShiftMirrorThetaHLL₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₃₅ cyclicShiftMirrorThetaHLL₅₃ cyclicShiftMirrorThetaHLSeg₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₃₅_eq_HLL₅₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₅ R R' S S' = cyclicShiftMirrorThetaHLL₅₃ R R' S S' := by
  rw [thetaHLSegMirror₃₅_eq_HLL₅₃]

/-- `HLF₉` with `HLSeg₃₅` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅x R R' S S') (assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLL₅₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₉_eq_HLL₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₉ R R' S S' = cyclicShiftMirrorThetaHLL₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₉ cyclicShiftMirrorThetaHLL₅₄
  rw [thetaHLSegMirror₃₅_eq_HLL₅₃_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅ (R R' S S' : B) := (assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) ≪≫ ((assocInvNat (braid R' R) (𝟙 S) (𝟙 S')).symm)

theorem thetaHLPairCMirror₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₀g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') ((braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅ R R' S S') (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₅₄_eq_HLF₁₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₅₄ R R' S S' = cyclicShiftMirrorThetaHLF₁₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₅₄ cyclicShiftMirrorThetaHLF₁₀g cyclicShiftMirrorThetaHLPair₅x cyclicShiftMirrorThetaHLL₅₃ cyclicShiftMirrorThetaHLPairC₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 5. -/
def cyclicShiftMirrorThetaHLF₁₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') ((braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (Iso.refl ((braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S')) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀g_eq_HLF₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀g R R' S S' = cyclicShiftMirrorThetaHLF₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀g cyclicShiftMirrorThetaHLF₁₀
  rw [thetaHLPairCMirror₅_eq]

theorem thetaHLFMirror₉_eq_HLF₁₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₀ R R' S S' := by
  rw [thetaHLFMirror₉_eq_HLL₅₄, thetaHLLMirror₅₄_eq_HLF₁₀g, thetaHLFMirror₁₀g_eq_HLF₁₀]

/-- `HLD₁₈` with `HLF₉` replaced by `HLF₁₀`. -/
def cyclicShiftMirrorThetaHLD₂₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₁₀ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₈_eq_HLD₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₈ R R' S S' = cyclicShiftMirrorThetaHLD₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₈ cyclicShiftMirrorThetaHLD₂₀
  rw [thetaHLFMirror₉_eq_HLF₁₀_d]

/-- `HLD₁₉` with `HLD₁₈` replaced by `HLD₂₀`. -/
def cyclicShiftMirrorThetaHLD₂₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₂₀ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₉_eq_HLD₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₉ R R' S S' = cyclicShiftMirrorThetaHLD₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₉ cyclicShiftMirrorThetaHLD₂₁
  rw [thetaHLDMirror₁₈_eq_HLD₂₀]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₃₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (assocCounit (R ⊗ R') S S') ≪⊗≫
    whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₃₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S' ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (tensorIdRight (braid R' R) S S') (assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₃₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₃₆_eq_HLL₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₆ R R' S S' = cyclicShiftMirrorThetaHLL₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₃₆ cyclicShiftMirrorThetaHLL₅₅ cyclicShiftMirrorThetaHLSeg₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₃₆_eq_HLL₅₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₃₆ R R' S S' = cyclicShiftMirrorThetaHLL₅₅ R R' S S' := by
  rw [thetaHLSegMirror₃₆_eq_HLL₅₅]

/-- `HLF₁₀` with `HLSeg₃₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₅₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (cyclicShiftMirrorThetaHLSeg₃₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') ((braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S' ≫ assoc (R ⊗ R') S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (Iso.refl ((braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S')) ≫ assocInv (R ⊗ R') S S')) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLL₅₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀_eq_HLL₅₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀ R R' S S' = cyclicShiftMirrorThetaHLL₅₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀ cyclicShiftMirrorThetaHLL₅₆
  rw [thetaHLSegMirror₃₆_eq_HLL₅₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₆Y (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ((tensorIdRight (braid R' R) S S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₅Y R R' S S') ((braid R' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (tensorIdRight (braid R' R) S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (R ⊗ R') S S').symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₆Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₆Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit (R ⊗ R') S S').symm)

theorem thetaHLPairMirror₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆ R R' S S' = cyclicShiftMirrorThetaHLPair₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₅₆_eq_HLF₁₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₅₆ R R' S S' = cyclicShiftMirrorThetaHLF₁₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₅₆ cyclicShiftMirrorThetaHLF₁₁g cyclicShiftMirrorThetaHLSeg₃₃ cyclicShiftMirrorThetaHLL₅₅ cyclicShiftMirrorThetaHLPair₆ cyclicShiftMirrorThetaHLPair₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 6. -/
def cyclicShiftMirrorThetaHLF₁₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₆x R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₃₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁g_eq_HLF₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁g R R' S S' = cyclicShiftMirrorThetaHLF₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁g cyclicShiftMirrorThetaHLF₁₁
  rw [thetaHLPairMirror₆_eq]

theorem thetaHLFMirror₁₀_eq_HLF₁₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₁ R R' S S' := by
  rw [thetaHLFMirror₁₀_eq_HLL₅₆, thetaHLLMirror₅₆_eq_HLF₁₁g, thetaHLFMirror₁₁g_eq_HLF₁₁]

/-- `HLD₂₀` with `HLF₁₀` replaced by `HLF₁₁`. -/
def cyclicShiftMirrorThetaHLD₂₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLF₁₁ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₀_eq_HLD₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₀ R R' S S' = cyclicShiftMirrorThetaHLD₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₀ cyclicShiftMirrorThetaHLD₂₂
  rw [thetaHLFMirror₁₀_eq_HLF₁₁_d]

/-- `HLD₂₁` with `HLD₂₀` replaced by `HLD₂₂`. -/
def cyclicShiftMirrorThetaHLD₂₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₂₂ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₂₁_eq_HLD₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₂₁ R R' S S' = cyclicShiftMirrorThetaHLD₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₂₁ cyclicShiftMirrorThetaHLD₂₃
  rw [thetaHLDMirror₂₀_eq_HLD₂₂]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₆ (R R' S S' : B) := ((assocCounit (R ⊗ R') S S').symm) ≪≫ (assocCounit (R ⊗ R') S S')

theorem thetaHLPairCMirror₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₆Y R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (cyclicShiftMirrorThetaHLPairC₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
