import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26eo

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 10

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 12: cancel (assocUnit R' S (S' ⊗ R)).symm with step 62 (right, 1 runs)
* reduction step 13: cancel pentagonator R' S S' R with step 63 (right, 1 runs)
* reduction step 14: cancel tensorIdLeft R' S (braid S' R) with step 59 (right, 1 runs)

Continued in Region6fT26eq.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₂₃_eq_HLF₂₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₃ R R' S S' = cyclicShiftMirrorThetaHLF₂₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₃ cyclicShiftMirrorThetaHLF₂₄g cyclicShiftMirrorThetaHLPair₁₂x vmate cyclicShiftMirrorThetaHLPairC₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 12. -/
def cyclicShiftMirrorThetaHLF₂₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₂ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (Iso.refl (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R))) (((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) (whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₄g_eq_HLF₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₄g R R' S S' = cyclicShiftMirrorThetaHLF₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₄g cyclicShiftMirrorThetaHLF₂₄
  rw [thetaHLPairCMirror₁₂_eq]

theorem thetaHLFMirror₂₃_eq_HLF₂₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₃ R R' S S' = cyclicShiftMirrorThetaHLF₂₄ R R' S S' := by
  rw [thetaHLFMirror₂₃_eq_HLF₂₄g, thetaHLFMirror₂₄g_eq_HLF₂₄]

/-- `HLD₅₈` with `HLF₂₃` replaced by `HLF₂₄`. -/
def cyclicShiftMirrorThetaHLD₅₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₄ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₈_eq_HLD₅₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₈ R R' S S' = cyclicShiftMirrorThetaHLD₅₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₈ cyclicShiftMirrorThetaHLD₅₉
  rw [thetaHLFMirror₂₃_eq_HLF₂₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₄₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₈₉ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHLSeg₅₃ R R' S S') ≪⊗≫
    whiskerRightIso (pentagonator R' S S' R) (assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₄₉_eq_HLL₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₉ R R' S S' = cyclicShiftMirrorThetaHLL₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₄₉ cyclicShiftMirrorThetaHLL₈₉ cyclicShiftMirrorThetaHLSeg₄₈ cyclicShiftMirrorThetaHLSeg₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₄₉_eq_HLL₈₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₄₉ R R' S S' = cyclicShiftMirrorThetaHLL₈₉ R R' S S' := by
  rw [thetaHLSegMirror₄₉_eq_HLL₈₉]

/-- `HLSeg₅₀` with `HLSeg₄₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₀ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₈₉ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₅₀_eq_HLL₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₀ R R' S S' = cyclicShiftMirrorThetaHLL₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₅₀ cyclicShiftMirrorThetaHLL₉₀
  rw [thetaHLSegMirror₄₉_eq_HLL₈₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₃ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHLSeg₅₄ R R' S S') ≪⊗≫
    whiskerRightIso (pentagonator R' S S' R) (assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₉₀_eq_HLL₉₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₉₀ R R' S S' = cyclicShiftMirrorThetaHLL₉₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₉₀ cyclicShiftMirrorThetaHLL₉₁ cyclicShiftMirrorThetaHLL₈₉ cyclicShiftMirrorThetaHLSeg₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₅₀_eq_HLL₉₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₀ R R' S S' = cyclicShiftMirrorThetaHLL₉₁ R R' S S' := by
  rw [thetaHLSegMirror₅₀_eq_HLL₉₀, thetaHLLMirror₉₀_eq_HLL₉₁]

/-- `HLF₂₄` with `HLSeg₅₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLL₉₁ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₂ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) (whiskerRightIso (Iso.refl (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R))) (((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) (whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₄_eq_HLL₉₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₄ R R' S S' = cyclicShiftMirrorThetaHLL₉₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₄ cyclicShiftMirrorThetaHLL₉₂
  rw [thetaHLSegMirror₅₀_eq_HLL₉₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₁₃Y (R R' S S' : B) :
    assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R)) (cyclicShiftMirrorThetaHLSeg₅₂ R R' S S') ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₁₃ (R R' S S' : B) := whiskerRightIso (pentagonator R' S S' R) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₁₃Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₁₃x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₁₃Y R R' S S') ≪≫ whiskerRightIso (pentagonator R' S S' R) _

theorem thetaHLPairMirror₁₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₃ R R' S S' = cyclicShiftMirrorThetaHLPair₁₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After KYB′#2ᵐ and SL-L, reduction step 13 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₅g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₃ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₉₂_eq_HLF₂₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₉₂ R R' S S' = cyclicShiftMirrorThetaHLF₂₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₉₂ cyclicShiftMirrorThetaHLF₂₅g cyclicShiftMirrorThetaHLL₉₁ cyclicShiftMirrorThetaHLPair₁₃ cyclicShiftMirrorThetaHLPair₁₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 13. -/
def cyclicShiftMirrorThetaHLF₂₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₃x R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso ((pentagonator R' S S' R).symm) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₅g_eq_HLF₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₅g R R' S S' = cyclicShiftMirrorThetaHLF₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₅g cyclicShiftMirrorThetaHLF₂₅
  rw [thetaHLPairMirror₁₃_eq]

theorem thetaHLFMirror₂₄_eq_HLF₂₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₄ R R' S S' = cyclicShiftMirrorThetaHLF₂₅ R R' S S' := by
  rw [thetaHLFMirror₂₄_eq_HLL₉₂, thetaHLLMirror₉₂_eq_HLF₂₅g, thetaHLFMirror₂₅g_eq_HLF₂₅]

/-- `HLD₅₉` with `HLF₂₄` replaced by `HLF₂₅`. -/
def cyclicShiftMirrorThetaHLD₆₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₅ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₉_eq_HLD₆₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₉ R R' S S' = cyclicShiftMirrorThetaHLD₆₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₉ cyclicShiftMirrorThetaHLD₆₀
  rw [thetaHLFMirror₂₄_eq_HLF₂₅_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₁₃ (R R' S S' : B) := (pentagonator R' S S' R) ≪≫ ((pentagonator R' S S' R).symm)

theorem thetaHLPairCMirror₁₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₁₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 13 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₆g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₃Y R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₁₃ R R' S S') ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₂₅_eq_HLF₂₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₅ R R' S S' = cyclicShiftMirrorThetaHLF₂₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₅ cyclicShiftMirrorThetaHLF₂₆g cyclicShiftMirrorThetaHLPair₁₃x cyclicShiftMirrorThetaHLPairC₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 13. -/
def cyclicShiftMirrorThetaHLF₂₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₄ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₃Y R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (Iso.refl ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R))) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₆g_eq_HLF₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₆g R R' S S' = cyclicShiftMirrorThetaHLF₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₆g cyclicShiftMirrorThetaHLF₂₆
  rw [thetaHLPairCMirror₁₃_eq]

theorem thetaHLFMirror₂₅_eq_HLF₂₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₅ R R' S S' = cyclicShiftMirrorThetaHLF₂₆ R R' S S' := by
  rw [thetaHLFMirror₂₅_eq_HLF₂₆g, thetaHLFMirror₂₆g_eq_HLF₂₆]

/-- `HLD₆₀` with `HLF₂₅` replaced by `HLF₂₆`. -/
def cyclicShiftMirrorThetaHLD₆₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₆ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₆₀_eq_HLD₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₆₀ R R' S S' = cyclicShiftMirrorThetaHLD₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₆₀ cyclicShiftMirrorThetaHLD₆₁
  rw [thetaHLFMirror₂₅_eq_HLF₂₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      assocInv R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S R S')) (assocInv R' S (R ⊗ S'))) ≪⊗≫
    assocInvNat (𝟙 R') (𝟙 S) (braid S' R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₃₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₃ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R)) (tensorIdLeft R' S (braid S' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSegMirror₁₃₀_eq_HLL₉₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S' = cyclicShiftMirrorThetaHLL₉₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₃₀ cyclicShiftMirrorThetaHLL₉₃ cyclicShiftMirrorThetaHLSeg₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₃₀_eq_HLL₉₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S' = cyclicShiftMirrorThetaHLL₉₃ R R' S S' := by
  rw [thetaHKSegMirror₁₃₀_eq_HLL₉₃]

/-- `HLSeg₅₃` with `HKSeg₁₃₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₄ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₉₃ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₅₃_eq_HLL₉₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₃ R R' S S' = cyclicShiftMirrorThetaHLL₉₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₅₃ cyclicShiftMirrorThetaHLL₉₄
  rw [thetaHKSegMirror₁₃₀_eq_HLL₉₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₅ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₅ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₆ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R)) (whiskerRightIso (tensorIdLeft R' S (braid S' R)) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₉₄_eq_HLL₉₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₉₄ R R' S S' = cyclicShiftMirrorThetaHLL₉₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₉₄ cyclicShiftMirrorThetaHLL₉₅ cyclicShiftMirrorThetaHLL₉₃ cyclicShiftMirrorThetaHLSeg₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₅₃_eq_HLL₉₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₃ R R' S S' = cyclicShiftMirrorThetaHLL₉₅ R R' S S' := by
  rw [thetaHLSegMirror₅₃_eq_HLL₉₄, thetaHLLMirror₉₄_eq_HLL₉₅]

/-- `HLSeg₅₄` with `HLSeg₅₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₆ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₉₅ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₅₄_eq_HLL₉₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₄ R R' S S' = cyclicShiftMirrorThetaHLL₉₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₅₄ cyclicShiftMirrorThetaHLL₉₆
  rw [thetaHLSegMirror₅₃_eq_HLL₉₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' S (S' ⊗ R) ≫ ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₆ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₇ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₅₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R)) (whiskerRightIso (tensorIdLeft R' S (braid S' R)) (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₉₆_eq_HLL₉₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₉₆ R R' S S' = cyclicShiftMirrorThetaHLL₉₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₉₆ cyclicShiftMirrorThetaHLL₉₇ cyclicShiftMirrorThetaHLL₉₅ cyclicShiftMirrorThetaHLSeg₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₅₄_eq_HLL₉₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₄ R R' S S' = cyclicShiftMirrorThetaHLL₉₇ R R' S S' := by
  rw [thetaHLSegMirror₅₄_eq_HLL₉₆, thetaHLLMirror₉₆_eq_HLL₉₇]

/-- `HLF₂₆` with `HLSeg₅₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₉₇ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₃Y R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (Iso.refl ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R))) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₆_eq_HLL₉₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₆ R R' S S' = cyclicShiftMirrorThetaHLL₉₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₆ cyclicShiftMirrorThetaHLL₉₈
  rw [thetaHLSegMirror₅₄_eq_HLL₉₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₈ (R R' S S' : B) :
    assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (braid S R) (𝟙 S')).symm) (assoc R' (R ⊗ S) S') ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (assocCounit R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₉₉ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≅
      ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHLSeg₅₈ R R' S S') ≪⊗≫
    whiskerRightIso ((tensorIdLeft R' S (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₅₁_eq_HLL₉₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₁ R R' S S' = cyclicShiftMirrorThetaHLL₉₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₅₁ cyclicShiftMirrorThetaHLL₉₉ cyclicShiftMirrorThetaHLSeg₅₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₅₁_eq_HLL₉₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₁ R R' S S' = cyclicShiftMirrorThetaHLL₉₉ R R' S S' := by
  rw [thetaHLSegMirror₅₁_eq_HLL₉₉]

/-- `HLSeg₅₂` with `HLSeg₅₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₀₀ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₄₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₉₉ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₅₂_eq_HLL₁₀₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₀₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₅₂ cyclicShiftMirrorThetaHLL₁₀₀
  rw [thetaHLSegMirror₅₁_eq_HLL₉₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₅₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₄₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₅₈ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₀₁ (R R' S S' : B) :
    (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      ((𝟙 R' ⊗ₘ 𝟙 S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₅₉ R R' S S') ≪⊗≫
    whiskerRightIso ((tensorIdLeft R' S (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₀₀_eq_HLL₁₀₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₀₀ R R' S S' = cyclicShiftMirrorThetaHLL₁₀₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₀₀ cyclicShiftMirrorThetaHLL₁₀₁ cyclicShiftMirrorThetaHLL₉₉ cyclicShiftMirrorThetaHLSeg₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₅₂_eq_HLL₁₀₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₅₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₀₁ R R' S S' := by
  rw [thetaHLSegMirror₅₂_eq_HLL₁₀₀, thetaHLLMirror₁₀₀_eq_HLL₁₀₁]

/-- `HLPair₁₃Y` with `HLSeg₅₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₀₂ (R R' S S' : B) :
    assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R)) (cyclicShiftMirrorThetaHLL₁₀₁ R R' S S') ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm) (assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (whiskerRightIso (assocCounit R' S (R ⊗ S')) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₁₃Y_eq_HLL₁₀₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₃Y R R' S S' = cyclicShiftMirrorThetaHLL₁₀₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₁₃Y cyclicShiftMirrorThetaHLL₁₀₂
  rw [thetaHLSegMirror₅₂_eq_HLL₁₀₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₆₀ (R R' S S' : B) :
    assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R)) (whiskerRightIso ((tensorIdLeft R' S (braid S' R)).symm) (assoc R' S (R ⊗ S'))) ≪⊗≫
    whiskerRightIso ((assocInvNat (𝟙 R') (𝟙 S) (braid S' R)).symm) (assoc R' S (R ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R))) (assocCounit R' S (R ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `HLPair₁₃Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₀₃ (R R' S S' : B) :
    assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S (S' ⊗ R) ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (cyclicShiftMirrorThetaHLSeg₅₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₆₀ R R' S S') ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₁₀₂_eq_HLL₁₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₁₀₂ R R' S S' = cyclicShiftMirrorThetaHLL₁₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₁₀₂ cyclicShiftMirrorThetaHLL₁₀₃ cyclicShiftMirrorThetaHLL₁₀₁ cyclicShiftMirrorThetaHLSeg₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPairMirror₁₃Y_eq_HLL₁₀₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₃Y R R' S S' = cyclicShiftMirrorThetaHLL₁₀₃ R R' S S' := by
  rw [thetaHLPairMirror₁₃Y_eq_HLL₁₀₂, thetaHLLMirror₁₀₂_eq_HLL₁₀₃]

/-- `HLF₂₆` with `HLPair₁₃Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₁₀₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₉₇ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₁₀₃ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (Iso.refl ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R))) ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₉₈_eq_HLL₁₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₉₈ R R' S S' = cyclicShiftMirrorThetaHLL₁₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₉₈ cyclicShiftMirrorThetaHLL₁₀₄
  rw [thetaHLPairMirror₁₃Y_eq_HLL₁₀₃_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₁₄ (R R' S S' : B) := whiskerRightIso (tensorIdLeft R' S (braid S' R)) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₅₉ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₁₄x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₅₉ R R' S S') ≪≫ whiskerRightIso (tensorIdLeft R' S (braid S' R)) _

end BraidedMonoidalBicategory
end Cattrace
