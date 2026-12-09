import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fi

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 30

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 21: cancel (whiskerLeftEquivCounit R' (assocCounit S' R S)).symm with step 25 (right, 1 runs)
* reduction step 22: cancel whiskerRightEquivCounit (assocCounit R' R S') S with step 20 (right, 1 runs)
* reduction step 23: cancel (pentagonator R' R S' S).symm with step 19 (right, 1 runs)
* reduction step 24: cancel assocUnit R' R (S' ⊗ S) with step 18 (right, 1 runs)
* reduction step 25: cancel tensorIdRight (braid R' R) S' S with step 15 (right, 1 runs)

Continued in Region6fT26fk.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- After FNᵐ and SL-L, reduction step 21. -/
def cyclicShiftMirrorThetaHLF₁₀₇ (R R' S S' : B) :
    assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ assoc S' R S) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₂x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀₇g_eq_HLF₁₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₇g R R' S S' = cyclicShiftMirrorThetaHLF₁₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀₇g cyclicShiftMirrorThetaHLF₁₀₇
  rw [thetaHLPairMirror₅₂_eq]

theorem thetaHLSegMirror₁₆₁_eq_HLF₁₀₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₆₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₀₇ R R' S S' := by
  rw [thetaHLSegMirror₁₆₁_eq_HLF₁₀₇g, thetaHLFMirror₁₀₇g_eq_HLF₁₀₇]

/-- `HLF₁₀₆` with `HLSeg₁₆₁` replaced by `HLF₁₀₇`. -/
def cyclicShiftMirrorThetaHLD₁₃₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₀₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R' ⊗ₘ assoc S' R S) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (whiskerLeftEquivCounit R' (assocCounit S' R S)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀₆_eq_HLD₁₃₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₃₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀₆ cyclicShiftMirrorThetaHLD₁₃₆
  rw [thetaHLSegMirror₁₆₁_eq_HLF₁₀₇_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₄₉ (R R' S S' : B) := ((whiskerLeftEquivCounit R' (assocCounit S' R S)).symm) ≪≫ (whiskerLeftEquivCounit R' (assocCounit S' R S))

theorem thetaHLPairCMirror₄₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₄₉ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After FNᵐ and SL-L, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₀₈g (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₄₅Y R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₄₉ R R' S S') (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLDMirror₁₃₆_eq_HLF₁₀₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₃₆ R R' S S' = cyclicShiftMirrorThetaHLF₁₀₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₃₆ cyclicShiftMirrorThetaHLF₁₀₈g cyclicShiftMirrorThetaHLF₁₀₇ cyclicShiftMirrorThetaHLPair₅₂x cyclicShiftMirrorThetaHLPairC₄₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 21. -/
def cyclicShiftMirrorThetaHLF₁₀₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₄₅Y R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀₈g_eq_HLF₁₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₈g R R' S S' = cyclicShiftMirrorThetaHLF₁₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀₈g cyclicShiftMirrorThetaHLF₁₀₈
  rw [thetaHLPairCMirror₄₉_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₂ (R R' S S' : B) :
    𝟙 (((R' ⊗ R) ⊗ S') ⊗ S) ≅
      (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S)) ≪⊗≫
    whiskerRightIso ((pentagonator R' R S' S).symm) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₄₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₇₇ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≅
      assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₂ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R' R S') S) (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₄₇_eq_HLL₂₇₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₄₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₇₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₄₇ cyclicShiftMirrorThetaHLL₂₇₇ cyclicShiftMirrorThetaHLSeg₁₆₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₄₇_eq_HLL₂₇₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₄₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₇₇ R R' S S' := by
  rw [thetaHLSegMirror₁₄₇_eq_HLL₂₇₇]

/-- `HLPair₄₅Y` with `HLSeg₁₄₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₇₈ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₂₇₇ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₄₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₄₅Y_eq_HLL₂₇₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄₅Y R R' S S' = cyclicShiftMirrorThetaHLL₂₇₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₄₅Y cyclicShiftMirrorThetaHLL₂₇₈
  rw [thetaHLSegMirror₁₄₇_eq_HLL₂₇₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₃ (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (assocCounit R' R S') S) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₃x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S')) ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit R' R S') S) _

theorem thetaHLPairMirror₅₃_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₃ R R' S S' = cyclicShiftMirrorThetaHLPair₅₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₀₉g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₂ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₃ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₄₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₇₈_eq_HLF₁₀₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₇₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₀₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₇₈ cyclicShiftMirrorThetaHLF₁₀₉g cyclicShiftMirrorThetaHLL₂₇₇ cyclicShiftMirrorThetaHLPair₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 22. -/
def cyclicShiftMirrorThetaHLF₁₀₉ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₂ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₃x R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₄₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀₉g_eq_HLF₁₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₉g R R' S S' = cyclicShiftMirrorThetaHLF₁₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀₉g cyclicShiftMirrorThetaHLF₁₀₉
  rw [thetaHLPairMirror₅₃_eq]

theorem thetaHLPairMirror₄₅Y_eq_HLF₁₀₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₄₅Y R R' S S' = cyclicShiftMirrorThetaHLF₁₀₉ R R' S S' := by
  rw [thetaHLPairMirror₄₅Y_eq_HLL₂₇₈, thetaHLLMirror₂₇₈_eq_HLF₁₀₉g, thetaHLFMirror₁₀₉g_eq_HLF₁₀₉]

/-- `HLF₁₀₈` with `HLPair₄₅Y` replaced by `HLF₁₀₉`. -/
def cyclicShiftMirrorThetaHLD₁₃₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₀₉ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀₈_eq_HLD₁₃₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₃₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀₈ cyclicShiftMirrorThetaHLD₁₃₇
  rw [thetaHLPairMirror₄₅Y_eq_HLF₁₀₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₃ (R R' S S' : B) :
    (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≅
      𝟙 (((R' ⊗ R) ⊗ S') ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R' R S' S) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S) ≪⊗≫
    (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₄₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₇₉ (R R' S S' : B) :
    assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S') S).symm) (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₄₉_eq_HLL₂₇₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₄₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₇₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₄₉ cyclicShiftMirrorThetaHLL₂₇₉ cyclicShiftMirrorThetaHLSeg₁₆₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₄₉_eq_HLL₂₇₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₄₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₇₉ R R' S S' := by
  rw [thetaHLSegMirror₁₄₉_eq_HLL₂₇₉]

/-- `HLF₁₀₉` with `HLSeg₁₄₉` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₀ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₂ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    cyclicShiftMirrorThetaHLPair₅₃x R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₂₇₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₀₉_eq_HLL₂₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₉ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₀₉ cyclicShiftMirrorThetaHLL₂₈₀
  rw [thetaHLSegMirror₁₄₉_eq_HLL₂₇₉_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₀ (R R' S S' : B) := (whiskerRightEquivCounit (assocCounit R' R S') S) ≪≫ ((whiskerRightEquivCounit (assocCounit R' R S') S).symm)

theorem thetaHLPairCMirror₅₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₀g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₂ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₀ R R' S S') (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₃ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₈₀_eq_HLF₁₁₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₈₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₈₀ cyclicShiftMirrorThetaHLF₁₁₀g cyclicShiftMirrorThetaHLPair₅₃x cyclicShiftMirrorThetaHLL₂₇₉ cyclicShiftMirrorThetaHLPairC₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 22. -/
def cyclicShiftMirrorThetaHLF₁₁₀ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₂ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S))) (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₃ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₀g_eq_HLF₁₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₀g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₀g cyclicShiftMirrorThetaHLF₁₁₀
  rw [thetaHLPairCMirror₅₀_eq]

theorem thetaHLFMirror₁₀₉_eq_HLF₁₁₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₀₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₀ R R' S S' := by
  rw [thetaHLFMirror₁₀₉_eq_HLL₂₈₀, thetaHLLMirror₂₈₀_eq_HLF₁₁₀g, thetaHLFMirror₁₁₀g_eq_HLF₁₁₀]

/-- `HLD₁₃₇` with `HLF₁₀₉` replaced by `HLF₁₁₀`. -/
def cyclicShiftMirrorThetaHLD₁₃₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₁₀ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₃₇_eq_HLD₁₃₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₃₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₃₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₃₇ cyclicShiftMirrorThetaHLD₁₃₈
  rw [thetaHLFMirror₁₀₉_eq_HLF₁₁₀_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₄ (R R' S S' : B) := whiskerRightIso ((pentagonator R' R S' S).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₄x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S')) ≪≫ whiskerRightIso ((pentagonator R' R S' S).symm) _

theorem thetaHLPairMirror₅₄_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₄ R R' S S' = cyclicShiftMirrorThetaHLPair₅₄x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 23 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₁g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₅₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₃ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₀_eq_HLF₁₁₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₀ cyclicShiftMirrorThetaHLF₁₁₁g cyclicShiftMirrorThetaHLSeg₁₆₂ cyclicShiftMirrorThetaHLPair₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 23. -/
def cyclicShiftMirrorThetaHLF₁₁₁ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₅₄x R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₃ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₁g_eq_HLF₁₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₁g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₁g cyclicShiftMirrorThetaHLF₁₁₁
  rw [thetaHLPairMirror₅₄_eq]

theorem thetaHLFMirror₁₁₀_eq_HLF₁₁₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₁ R R' S S' := by
  rw [thetaHLFMirror₁₁₀_eq_HLF₁₁₁g, thetaHLFMirror₁₁₁g_eq_HLF₁₁₁]

/-- `HLD₁₃₈` with `HLF₁₁₀` replaced by `HLF₁₁₁`. -/
def cyclicShiftMirrorThetaHLD₁₃₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₁₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₃₈_eq_HLD₁₃₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₃₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₃₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₃₈ cyclicShiftMirrorThetaHLD₁₃₉
  rw [thetaHLFMirror₁₁₀_eq_HLF₁₁₁_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₁ (R R' S S' : B) := ((pentagonator R' R S' S).symm) ≪≫ (pentagonator R' R S' S)

theorem thetaHLPairCMirror₅₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After FNᵐ and SL-L, reduction step 23 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₂g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₁ R R' S S') (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₁_eq_HLF₁₁₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₁ cyclicShiftMirrorThetaHLF₁₁₂g cyclicShiftMirrorThetaHLPair₅₄x cyclicShiftMirrorThetaHLSeg₁₆₃ cyclicShiftMirrorThetaHLPairC₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 23. -/
def cyclicShiftMirrorThetaHLF₁₁₂ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ assocInv R' R (S' ⊗ S)) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S))) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₂g_eq_HLF₁₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₂g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₂g cyclicShiftMirrorThetaHLF₁₁₂
  rw [thetaHLPairCMirror₅₁_eq]

theorem thetaHLFMirror₁₁₁_eq_HLF₁₁₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₂ R R' S S' := by
  rw [thetaHLFMirror₁₁₁_eq_HLF₁₁₂g, thetaHLFMirror₁₁₂g_eq_HLF₁₁₂]

/-- `HLD₁₃₉` with `HLF₁₁₁` replaced by `HLF₁₁₂`. -/
def cyclicShiftMirrorThetaHLD₁₄₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₁₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₃₉_eq_HLD₁₄₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₃₉ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₃₉ cyclicShiftMirrorThetaHLD₁₄₀
  rw [thetaHLFMirror₁₁₁_eq_HLF₁₁₂_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₅₅ (R R' S S' : B) := whiskerRightIso (assocUnit R' R (S' ⊗ S)) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₅₅x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪≫ whiskerRightIso (assocUnit R' R (S' ⊗ S)) _

theorem thetaHLPairMirror₅₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₅ R R' S S' = cyclicShiftMirrorThetaHLPair₅₅x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 24 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₃g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLPair₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₂_eq_HLF₁₁₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₂ cyclicShiftMirrorThetaHLF₁₁₃g compUnit₂ cyclicShiftMirrorThetaHLPair₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 24. -/
def cyclicShiftMirrorThetaHLF₁₁₃ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLPair₅₅x R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₃g_eq_HLF₁₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₃g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₃g cyclicShiftMirrorThetaHLF₁₁₃
  rw [thetaHLPairMirror₅₅_eq]

theorem thetaHLFMirror₁₁₂_eq_HLF₁₁₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₃ R R' S S' := by
  rw [thetaHLFMirror₁₁₂_eq_HLF₁₁₃g, thetaHLFMirror₁₁₃g_eq_HLF₁₁₃]

/-- `HLD₁₄₀` with `HLF₁₁₂` replaced by `HLF₁₁₃`. -/
def cyclicShiftMirrorThetaHLD₁₄₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₁₃ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₀_eq_HLD₁₄₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₀ cyclicShiftMirrorThetaHLD₁₄₁
  rw [thetaHLFMirror₁₁₂_eq_HLF₁₁₃_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₂ (R R' S S' : B) := (assocUnit R' R (S' ⊗ S)) ≪≫ ((assocUnit R' R (S' ⊗ S)).symm)

theorem thetaHLPairCMirror₅₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₂ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 24 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₁₄g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₂ R R' S S') (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₁₃_eq_HLF₁₁₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₃ cyclicShiftMirrorThetaHLF₁₁₄g cyclicShiftMirrorThetaHLPair₅₅x compUnit₂ cyclicShiftMirrorThetaHLPairC₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 24. -/
def cyclicShiftMirrorThetaHLF₁₁₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLPair₄₄Y R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₁₄g_eq_HLF₁₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₄g R R' S S' = cyclicShiftMirrorThetaHLF₁₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₁₄g cyclicShiftMirrorThetaHLF₁₁₄
  rw [thetaHLPairCMirror₅₂_eq]

theorem thetaHLFMirror₁₁₃_eq_HLF₁₁₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₁₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₁₄ R R' S S' := by
  rw [thetaHLFMirror₁₁₃_eq_HLF₁₁₄g, thetaHLFMirror₁₁₄g_eq_HLF₁₁₄]

/-- `HLD₁₄₁` with `HLF₁₁₃` replaced by `HLF₁₁₄`. -/
def cyclicShiftMirrorThetaHLD₁₄₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₁₄ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₄₁_eq_HLD₁₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₄₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₄₁ cyclicShiftMirrorThetaHLD₁₄₂
  rw [thetaHLFMirror₁₁₃_eq_HLF₁₁₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₄ (R R' S S' : B) :
    assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHKPair₄₇Y R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (cyclicShiftMirrorThetaHKSeg₁₆₁ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₀₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₁ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerRightIso (tensorIdRight (braid R' R) S' S) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftMirrorThetaHLSeg₁₆₄ R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
