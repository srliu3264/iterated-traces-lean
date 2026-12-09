import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26em

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 8

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 9: cancel pentagonator R' R S S' with step 52 (right, 1 runs)
* reduction step 10: cancel (whiskerRightEquivCounit (assocCounit R' R S) S').symm with step 51 (right, 1 runs)
* reduction step 11: cancel assocCounit (R' ⊗ S) S' R with step 66 (right, 1 runs)

Continued in Region6fT26eo.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem thetaHLDMirror₃₇_eq_HLD₄₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₇ R R' S S' = cyclicShiftMirrorThetaHLD₄₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₇ cyclicShiftMirrorThetaHLD₄₁
  rw [thetaHLDMirror₃₆_eq_HLD₄₀]

/-- `HLD₃₈` with `HLD₃₇` replaced by `HLD₄₁`. -/
def cyclicShiftMirrorThetaHLD₄₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₄₁ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₈_eq_HLD₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₈ R R' S S' = cyclicShiftMirrorThetaHLD₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₈ cyclicShiftMirrorThetaHLD₄₂
  rw [thetaHLDMirror₃₇_eq_HLD₄₁]

/-- `HLD₃₉` with `HLD₃₈` replaced by `HLD₄₂`. -/
def cyclicShiftMirrorThetaHLD₄₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₄₂ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₃₉_eq_HLD₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₃₉ R R' S S' = cyclicShiftMirrorThetaHLD₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₃₉ cyclicShiftMirrorThetaHLD₄₃
  rw [thetaHLDMirror₃₈_eq_HLD₄₂]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₉ (R R' S S' : B) := (pentagonator R' R S S') ≪≫ ((pentagonator R' R S S').symm)

theorem thetaHLPairCMirror₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 9 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₈g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₉ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S) S') (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S')))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₇_eq_HLF₁₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₇ cyclicShiftMirrorThetaHLF₁₈g cyclicShiftMirrorThetaHLPair₉x cyclicShiftMirrorThetaHLSeg₃₉ cyclicShiftMirrorThetaHLPairC₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 9. -/
def cyclicShiftMirrorThetaHLF₁₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₀ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ (assoc R' R S ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S')) (whiskerRightIso (Iso.refl ((assoc R' R S ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S'))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S) S') (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S')))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₈g_eq_HLF₁₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₈g R R' S S' = cyclicShiftMirrorThetaHLF₁₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₈g cyclicShiftMirrorThetaHLF₁₈
  rw [thetaHLPairCMirror₉_eq]

theorem thetaHLFMirror₁₇_eq_HLF₁₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₈ R R' S S' := by
  rw [thetaHLFMirror₁₇_eq_HLF₁₈g, thetaHLFMirror₁₈g_eq_HLF₁₈]

/-- `HLD₄₀` with `HLF₁₇` replaced by `HLF₁₈`. -/
def cyclicShiftMirrorThetaHLD₄₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₁₈ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₀_eq_HLD₄₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₀ R R' S S' = cyclicShiftMirrorThetaHLD₄₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₀ cyclicShiftMirrorThetaHLD₄₄
  rw [thetaHLFMirror₁₇_eq_HLF₁₈_d]

/-- `HLD₄₁` with `HLD₄₀` replaced by `HLD₄₄`. -/
def cyclicShiftMirrorThetaHLD₄₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₄₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₁_eq_HLD₄₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₁ R R' S S' = cyclicShiftMirrorThetaHLD₄₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₁ cyclicShiftMirrorThetaHLD₄₅
  rw [thetaHLDMirror₄₀_eq_HLD₄₄]

/-- `HLD₄₂` with `HLD₄₁` replaced by `HLD₄₅`. -/
def cyclicShiftMirrorThetaHLD₄₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₄₅ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₂_eq_HLD₄₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₂ R R' S S' = cyclicShiftMirrorThetaHLD₄₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₂ cyclicShiftMirrorThetaHLD₄₆
  rw [thetaHLDMirror₄₁_eq_HLD₄₅]

/-- `HLD₄₃` with `HLD₄₂` replaced by `HLD₄₆`. -/
def cyclicShiftMirrorThetaHLD₄₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₄₆ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₃_eq_HLD₄₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₃ R R' S S' = cyclicShiftMirrorThetaHLD₄₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₃ cyclicShiftMirrorThetaHLD₄₇
  rw [thetaHLDMirror₄₂_eq_HLD₄₆]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₁₀ (R R' S S' : B) := whiskerLeftIso _ ((whiskerRightEquivCounit (assocCounit R' R S) S').symm) ≪≫ whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₁₀x (R R' S S' : B) := whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerRightEquivCounit (assocCounit R' R S) S').symm)

theorem thetaHLPairMirror₁₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₁₀ R R' S S' = cyclicShiftMirrorThetaHLPair₁₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2ᵐ and SL-L, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₉g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₀ R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S) S') (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S')))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₈_eq_HLF₁₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₈ cyclicShiftMirrorThetaHLF₁₉g cyclicShiftMirrorThetaHLSeg₄₀ cyclicShiftMirrorThetaHLPair₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 10. -/
def cyclicShiftMirrorThetaHLF₁₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₁₀x R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit R' R S) S') (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S')))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₉g_eq_HLF₁₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₉g R R' S S' = cyclicShiftMirrorThetaHLF₁₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₉g cyclicShiftMirrorThetaHLF₁₉
  rw [thetaHLPairMirror₁₀_eq]

theorem thetaHLFMirror₁₈_eq_HLF₁₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₉ R R' S S' := by
  rw [thetaHLFMirror₁₈_eq_HLF₁₉g, thetaHLFMirror₁₉g_eq_HLF₁₉]

/-- `HLD₄₄` with `HLF₁₈` replaced by `HLF₁₉`. -/
def cyclicShiftMirrorThetaHLD₄₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₁₉ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₄_eq_HLD₄₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₄ R R' S S' = cyclicShiftMirrorThetaHLD₄₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₄ cyclicShiftMirrorThetaHLD₄₈
  rw [thetaHLFMirror₁₈_eq_HLF₁₉_d]

/-- `HLD₄₅` with `HLD₄₄` replaced by `HLD₄₈`. -/
def cyclicShiftMirrorThetaHLD₄₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₄₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₅_eq_HLD₄₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₅ R R' S S' = cyclicShiftMirrorThetaHLD₄₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₅ cyclicShiftMirrorThetaHLD₄₉
  rw [thetaHLDMirror₄₄_eq_HLD₄₈]

/-- `HLD₄₆` with `HLD₄₅` replaced by `HLD₄₉`. -/
def cyclicShiftMirrorThetaHLD₅₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₄₉ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₆_eq_HLD₅₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₆ R R' S S' = cyclicShiftMirrorThetaHLD₅₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₆ cyclicShiftMirrorThetaHLD₅₀
  rw [thetaHLDMirror₄₅_eq_HLD₄₉]

/-- `HLD₄₇` with `HLD₄₆` replaced by `HLD₅₀`. -/
def cyclicShiftMirrorThetaHLD₅₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₅₀ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₇_eq_HLD₅₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₇ R R' S S' = cyclicShiftMirrorThetaHLD₅₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₇ cyclicShiftMirrorThetaHLD₅₁
  rw [thetaHLDMirror₄₆_eq_HLD₅₀]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₁₀ (R R' S S' : B) := ((whiskerRightEquivCounit (assocCounit R' R S) S').symm) ≪≫ (whiskerRightEquivCounit (assocCounit R' R S) S')

theorem thetaHLPairCMirror₁₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₁₀ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2ᵐ and SL-L, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₂₀g (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S') (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₁₀ R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S'))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₉_eq_HLF₂₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₂₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₉ cyclicShiftMirrorThetaHLF₂₀g cyclicShiftMirrorThetaHLPair₁₀x compCounit₂ cyclicShiftMirrorThetaHLPairC₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2ᵐ and SL-L, reduction step 10. -/
def cyclicShiftMirrorThetaHLF₂₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPair₄Y R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S') (whiskerRightIso (Iso.refl (𝟙 _)) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S'))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₀g_eq_HLF₂₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₀g R R' S S' = cyclicShiftMirrorThetaHLF₂₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₀g cyclicShiftMirrorThetaHLF₂₀
  rw [thetaHLPairCMirror₁₀_eq]

theorem thetaHLFMirror₁₉_eq_HLF₂₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₉ R R' S S' = cyclicShiftMirrorThetaHLF₂₀ R R' S S' := by
  rw [thetaHLFMirror₁₉_eq_HLF₂₀g, thetaHLFMirror₂₀g_eq_HLF₂₀]

/-- `HLD₄₈` with `HLF₁₉` replaced by `HLF₂₀`. -/
def cyclicShiftMirrorThetaHLD₅₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLF₂₀ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₈_eq_HLD₅₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₈ R R' S S' = cyclicShiftMirrorThetaHLD₅₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₈ cyclicShiftMirrorThetaHLD₅₂
  rw [thetaHLFMirror₁₉_eq_HLF₂₀_d]

/-- `HLD₄₉` with `HLD₄₈` replaced by `HLD₅₂`. -/
def cyclicShiftMirrorThetaHLD₅₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ assocInv R' (S ⊗ R) S' ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₅₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S') (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₄₉_eq_HLD₅₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₄₉ R R' S S' = cyclicShiftMirrorThetaHLD₅₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₄₉ cyclicShiftMirrorThetaHLD₅₃
  rw [thetaHLDMirror₄₈_eq_HLD₅₂]

/-- `HLD₅₀` with `HLD₄₉` replaced by `HLD₅₃`. -/
def cyclicShiftMirrorThetaHLD₅₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLD₅₃ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₃₂ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₀_eq_HLD₅₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₀ R R' S S' = cyclicShiftMirrorThetaHLD₅₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₀ cyclicShiftMirrorThetaHLD₅₄
  rw [thetaHLDMirror₄₉_eq_HLD₅₃]

/-- `HLD₅₁` with `HLD₅₀` replaced by `HLD₅₄`. -/
def cyclicShiftMirrorThetaHLD₅₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₂₆ R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (Iso.refl (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLD₅₄ R R' S S') (assoc R R' (S ⊗ S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₂₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₁_eq_HLD₅₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₁ R R' S S' = cyclicShiftMirrorThetaHLD₅₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₁ cyclicShiftMirrorThetaHLD₅₅
  rw [thetaHLDMirror₅₀_eq_HLD₅₄]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₁ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≅
      assoc (R' ⊗ S) S' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R' S S' R) (assocInv R' S (S' ⊗ R)) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R) ((assocUnit R' S (S' ⊗ R)).symm) ≪⊗≫
    Iso.refl _

/-- `HKPair₂₈Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ assocInv R' S (S' ⊗ R) ≅
      𝟙 ((R' ⊗ S) ⊗ (S' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHLSeg₄₁ R R' S S') ≪⊗≫
    assocCounit (R' ⊗ S) S' R ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPairMirror₂₈Y_eq_HLL₆₃ (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂₈Y R R' S S' = cyclicShiftMirrorThetaHLL₆₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKPair₂₈Y cyclicShiftMirrorThetaHLL₆₃ cyclicShiftMirrorThetaHLSeg₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPairMirror₂₈Y_eq_HLL₆₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKPair₂₈Y R R' S S' = cyclicShiftMirrorThetaHLL₆₃ R R' S S' := by
  rw [thetaHKPairMirror₂₈Y_eq_HLL₆₃]

/-- `HKSeg₁₃₁` with `HKPair₂₈Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₆₃ R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₃₁_eq_HLL₆₄ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S' = cyclicShiftMirrorThetaHLL₆₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₃₁ cyclicShiftMirrorThetaHLL₆₄
  rw [thetaHKPairMirror₂₈Y_eq_HLL₆₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₂ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) (cyclicShiftMirrorThetaHKSeg₁₃₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₁ R R' S S') ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₃₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ assoc S R S') ≫ assocInv R' S (R ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHLSeg₄₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₆₄_eq_HLL₆₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₆₄ R R' S S' = cyclicShiftMirrorThetaHLL₆₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₆₄ cyclicShiftMirrorThetaHLL₆₅ cyclicShiftMirrorThetaHLL₆₃ cyclicShiftMirrorThetaHLSeg₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₃₁_eq_HLL₆₅_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₃₁ R R' S S' = cyclicShiftMirrorThetaHLL₆₅ R R' S S' := by
  rw [thetaHKSegMirror₁₃₁_eq_HLL₆₄, thetaHLLMirror₆₄_eq_HLL₆₅]

/-- `HKSeg₁₉₇` with `HKSeg₁₃₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₆ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₆₅ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

theorem thetaHKSegMirror₁₉₇_eq_HLL₆₆ (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉₇ R R' S S' = cyclicShiftMirrorThetaHLL₆₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHKSeg₁₉₇ cyclicShiftMirrorThetaHLL₆₆
  rw [thetaHKSegMirror₁₃₁_eq_HLL₆₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₃ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (cyclicShiftMirrorThetaHKSeg₁₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₂ R R' S S') (assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₉₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₇ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHLSeg₄₃ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₆₆_eq_HLL₆₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₆₆ R R' S S' = cyclicShiftMirrorThetaHLL₆₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₆₆ cyclicShiftMirrorThetaHLL₆₇ cyclicShiftMirrorThetaHLL₆₅ cyclicShiftMirrorThetaHLSeg₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSegMirror₁₉₇_eq_HLL₆₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHKSeg₁₉₇ R R' S S' = cyclicShiftMirrorThetaHLL₆₇ R R' S S' := by
  rw [thetaHKSegMirror₁₉₇_eq_HLL₆₆, thetaHLLMirror₆₆_eq_HLL₆₇]

/-- `HLSeg₂₉` with `HKSeg₁₉₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₈ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ assocInv R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₆₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (assocUnit R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₂₉_eq_HLL₆₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₂₉ R R' S S' = cyclicShiftMirrorThetaHLL₆₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₂₉ cyclicShiftMirrorThetaHLL₆₈
  rw [thetaHKSegMirror₁₉₇_eq_HLL₆₇_cut]

/-- `HLSeg₂₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₆₉ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ assocInv R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHLSeg₄₃ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (assocUnit R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₆₈_eq_HLL₆₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₆₈ R R' S S' = cyclicShiftMirrorThetaHLL₆₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₆₈ cyclicShiftMirrorThetaHLL₆₉ cyclicShiftMirrorThetaHLL₆₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₂₉_eq_HLL₆₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₂₉ R R' S S' = cyclicShiftMirrorThetaHLL₆₉ R R' S S' := by
  rw [thetaHLSegMirror₂₉_eq_HLL₆₈, thetaHLLMirror₆₈_eq_HLL₆₉]

/-- `HLPair₄Y` with `HLSeg₂₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₀ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLL₆₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S') (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S S')) (assocInv R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₄Y_eq_HLL₇₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄Y R R' S S' = cyclicShiftMirrorThetaHLL₇₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₄Y cyclicShiftMirrorThetaHLL₇₀
  rw [thetaHLSegMirror₂₉_eq_HLL₆₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₄ (R R' S S' : B) :
    𝟙 ((R' ⊗ (R ⊗ S)) ⊗ S') ≅
      assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    assocUnit R' (R ⊗ S) S' ≪⊗≫
    whiskerLeftIso (assoc R' (R ⊗ S) S') (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S S')) (assocInv R' (R ⊗ S) S')) ≪⊗≫
    Iso.refl _

/-- `HLPair₄Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ assocInv R' (R ⊗ S) S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (cyclicShiftMirrorThetaHLSeg₄₃ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (cyclicShiftMirrorThetaHLSeg₄₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₇₀_eq_HLL₇₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₇₀ R R' S S' = cyclicShiftMirrorThetaHLL₇₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₇₀ cyclicShiftMirrorThetaHLL₇₁ cyclicShiftMirrorThetaHLL₆₉ cyclicShiftMirrorThetaHLSeg₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPairMirror₄Y_eq_HLL₇₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄Y R R' S S' = cyclicShiftMirrorThetaHLL₇₁ R R' S S' := by
  rw [thetaHLPairMirror₄Y_eq_HLL₇₀, thetaHLLMirror₇₀_eq_HLL₇₁]

/-- `HLF₂₀` with `HLPair₄Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₂ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₇₁ R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ assocInv R S S') ≫ assocInv R' (R ⊗ S) S') (whiskerRightIso (Iso.refl (𝟙 _)) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S'))) (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₂₀_eq_HLL₇₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₀ R R' S S' = cyclicShiftMirrorThetaHLL₇₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₂₀ cyclicShiftMirrorThetaHLL₇₂
  rw [thetaHLPairMirror₄Y_eq_HLL₇₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₅ (R R' S S' : B) :
    (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≅
      assoc (R' ⊗ S) S' R ≫ (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) ((assocCounit R' (R ⊗ S) S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₃ R R' S S') (assoc R' (R ⊗ S) S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₄₆ (R R' S S' : B) :
    assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≅
      assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₄ R R' S S') (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) ≪⊗≫
    whiskerLeftIso (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (compCounit₂ (assocCounit R' (R ⊗ S) S') (whiskerLeftEquivCounit R' (assocCounit R S S'))) ≪⊗≫
    Iso.refl _

/-- `HLF₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₃ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₆ R R' S S') (assocInv R' R (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₇₂_eq_HLL₇₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₇₂ R R' S S' = cyclicShiftMirrorThetaHLL₇₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₇₂ cyclicShiftMirrorThetaHLL₇₃ cyclicShiftMirrorThetaHLL₇₁ cyclicShiftMirrorThetaHLSeg₄₅ cyclicShiftMirrorThetaHLSeg₄₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₂₀_eq_HLL₇₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₂₀ R R' S S' = cyclicShiftMirrorThetaHLL₇₃ R R' S S' := by
  rw [thetaHLFMirror₂₀_eq_HLL₇₂, thetaHLLMirror₇₂_eq_HLL₇₃]

/-- `HLD₅₂` with `HLF₂₀` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₄ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₇₃ R R' S S') ((braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (Iso.refl ((braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₅₂_eq_HLL₇₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₅₂ R R' S S' = cyclicShiftMirrorThetaHLL₇₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₅₂ cyclicShiftMirrorThetaHLL₇₄
  rw [thetaHLFMirror₂₀_eq_HLL₇₃_cut]

/-- `HLD₅₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₇₅ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₅ R R' S S') ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₄₆ R R' S S') (assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
