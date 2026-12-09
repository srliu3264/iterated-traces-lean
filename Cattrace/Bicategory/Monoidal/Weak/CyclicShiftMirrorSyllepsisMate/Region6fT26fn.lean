import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fm

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 34

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 1: slide (whiskerLeftEquivCounit R (assocCounit R' S' S)).symm before, then cancel; cancel whiskerLeftEquivUnit R (assocUnit R' S' S) with step 9 (right, 1 runs)
* reduction step 2: slide (assocCounit R (R' ⊗ S') S).symm before, then cancel; cancel assocUnit R (R' ⊗ S') S with step 8 (right, 1 runs)
* reduction step 3: slide (whiskerRightEquivCounit (assocCounit R R' S') S).symm before, then cancel; cancel (pentagonator R R' S' S).symm with step 4 (right, 1 runs)

Continued in Region6fT26fo.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The pentagonator against its full mate's full mate, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₂g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₀₁_eq_HLF₁₃₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₀₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₀₁ cyclicShiftMirrorThetaHLF₁₃₂g cyclicShiftMirrorThetaHLL₃₀₀ cyclicShiftMirrorThetaHLPair₆₅ cyclicShiftMirrorThetaHLPair₆₅Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 1. -/
def cyclicShiftMirrorThetaHLF₁₃₂ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₅x R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₄Y R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₂g_eq_HLF₁₃₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₂g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₂g cyclicShiftMirrorThetaHLF₁₃₂
  rw [thetaHLPairMirror₆₅_eq]

theorem thetaHLDMirror₁₆₉_eq_HLF₁₃₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₂ R R' S S' := by
  rw [thetaHLDMirror₁₆₉_eq_HLL₃₀₁, thetaHLLMirror₃₀₁_eq_HLF₁₃₂g, thetaHLFMirror₁₃₂g_eq_HLF₁₃₂]

/-- `HLD₁₇₀` with `HLD₁₆₉` replaced by `HLF₁₃₂`. -/
def cyclicShiftMirrorThetaHLD₁₇₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₀_eq_HLD₁₇₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₀ cyclicShiftMirrorThetaHLD₁₇₁
  rw [thetaHLDMirror₁₆₉_eq_HLF₁₃₂_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₆ (R R' S S' : B) := (whiskerLeftEquivUnit R (assocUnit R' S' S)) ≪≫ ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm)

theorem thetaHLPairCMirror₅₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₆ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The pentagonator against its full mate's full mate, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₃g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₅Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₆ R R' S S') (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₃₂_eq_HLF₁₃₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₂ cyclicShiftMirrorThetaHLF₁₃₃g cyclicShiftMirrorThetaHLPair₆₅x cyclicShiftMirrorThetaHLPair₆₄Y cyclicShiftMirrorThetaHLPairC₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 1. -/
def cyclicShiftMirrorThetaHLF₁₃₃ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₅Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₃g_eq_HLF₁₃₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₃g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₃g cyclicShiftMirrorThetaHLF₁₃₃
  rw [thetaHLPairCMirror₅₆_eq]

theorem thetaHLFMirror₁₃₂_eq_HLF₁₃₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₃ R R' S S' := by
  rw [thetaHLFMirror₁₃₂_eq_HLF₁₃₃g, thetaHLFMirror₁₃₃g_eq_HLF₁₃₃]

/-- `HLD₁₇₁` with `HLF₁₃₂` replaced by `HLF₁₃₃`. -/
def cyclicShiftMirrorThetaHLD₁₇₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₃ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₁_eq_HLD₁₇₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₁ cyclicShiftMirrorThetaHLD₁₇₂
  rw [thetaHLFMirror₁₃₂_eq_HLF₁₃₃_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₅ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) (pentagonator R R' S' S) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLSeg₁₇₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₇₃_eq_HLL₃₀₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₃ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₃ cyclicShiftMirrorThetaHLL₃₀₂ cyclicShiftMirrorThetaHLSeg₁₇₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₇₃_eq_HLL₃₀₂_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₃ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₂ R R' S S' := by
  rw [thetaHLSegMirror₁₇₃_eq_HLL₃₀₂]

/-- `HLSeg₁₇₄` with `HLSeg₁₇₃` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₃₀₂ R R' S S') (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₇₄_eq_HLL₃₀₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₄ cyclicShiftMirrorThetaHLL₃₀₃
  rw [thetaHLSegMirror₁₇₃_eq_HLL₃₀₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₆ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₅ R R' S S') (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₇₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLSeg₁₇₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₀₃_eq_HLL₃₀₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₀₃ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₀₃ cyclicShiftMirrorThetaHLL₃₀₄ cyclicShiftMirrorThetaHLL₃₀₂ cyclicShiftMirrorThetaHLSeg₁₇₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₇₄_eq_HLL₃₀₄_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₄ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₄ R R' S S' := by
  rw [thetaHLSegMirror₁₇₄_eq_HLL₃₀₃, thetaHLLMirror₃₀₃_eq_HLL₃₀₄]

/-- `HLPair₆₅Y` with `HLSeg₁₇₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₃₀₄ R R' S S') (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) ((assocUnit (R ⊗ R') S' S).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLPairMirror₆₅Y_eq_HLL₃₀₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₅Y R R' S S' = cyclicShiftMirrorThetaHLL₃₀₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₆₅Y cyclicShiftMirrorThetaHLL₃₀₅
  rw [thetaHLSegMirror₁₇₄_eq_HLL₃₀₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₇ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₆ R R' S S') (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) ((assocUnit (R ⊗ R') S' S).symm) ≪⊗≫
    Iso.refl _

/-- `HLPair₆₅Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₀₅_eq_HLL₃₀₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₀₅ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₀₅ cyclicShiftMirrorThetaHLL₃₀₆ cyclicShiftMirrorThetaHLL₃₀₄ cyclicShiftMirrorThetaHLSeg₁₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPairMirror₆₅Y_eq_HLL₃₀₆_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₅Y R R' S S' = cyclicShiftMirrorThetaHLL₃₀₆ R R' S S' := by
  rw [thetaHLPairMirror₆₅Y_eq_HLL₃₀₅, thetaHLLMirror₃₀₅_eq_HLL₃₀₆]

/-- `HLF₁₃₃` with `HLPair₆₅Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₇ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLL₃₀₆ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₃_eq_HLL₃₀₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₃ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₃ cyclicShiftMirrorThetaHLL₃₀₇
  rw [thetaHLPairMirror₆₅Y_eq_HLL₃₀₆_cut]

/-- The pentagonator against its full mate's full mate, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₄g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (λ_ (assoc R (R' ⊗ S') S) ≪≫ (ρ_ (assoc R (R' ⊗ S') S)).symm ≪≫ whiskerLeftIso (assoc R (R' ⊗ S') S) ((assocCounit R (R' ⊗ S') S).symm) ≪≫ (α_ (assoc R (R' ⊗ S') S) (assocInv R (R' ⊗ S') S) (assoc R (R' ⊗ S') S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₀₇_eq_HLF₁₃₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₀₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₀₇ cyclicShiftMirrorThetaHLF₁₃₄g cyclicShiftMirrorThetaHLL₃₀₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 2. -/
def cyclicShiftMirrorThetaHLF₁₃₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso (assocUnit R (R' ⊗ S') S) (assoc R (R' ⊗ S') S)) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₄g_eq_HLF₁₃₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₄g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₄g cyclicShiftMirrorThetaHLF₁₃₄
  rw [show λ_ (assoc R (R' ⊗ S') S) ≪≫ (ρ_ (assoc R (R' ⊗ S') S)).symm ≪≫ whiskerLeftIso (assoc R (R' ⊗ S') S) ((assocCounit R (R' ⊗ S') S).symm) ≪≫ (α_ (assoc R (R' ⊗ S') S) (assocInv R (R' ⊗ S') S) (assoc R (R' ⊗ S') S)).symm = whiskerRightIso (assocUnit R (R' ⊗ S') S) (assoc R (R' ⊗ S') S) from (whiskerRightIso_unit_eq_of_triangle (assocUnit R (R' ⊗ S') S) (assocCounit R (R' ⊗ S') S) (assocUnit_assocCounit_left R (R' ⊗ S') S)).symm]

theorem thetaHLFMirror₁₃₃_eq_HLF₁₃₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₄ R R' S S' := by
  rw [thetaHLFMirror₁₃₃_eq_HLL₃₀₇, thetaHLLMirror₃₀₇_eq_HLF₁₃₄g, thetaHLFMirror₁₃₄g_eq_HLF₁₃₄]

/-- `HLD₁₇₂` with `HLF₁₃₃` replaced by `HLF₁₃₄`. -/
def cyclicShiftMirrorThetaHLD₁₇₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₄ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₂_eq_HLD₁₇₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₂ cyclicShiftMirrorThetaHLD₁₇₃
  rw [thetaHLFMirror₁₃₃_eq_HLF₁₃₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₈ (R R' S S' : B) :
    𝟙 (((R ⊗ R') ⊗ S') ⊗ S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S' ≪⊗≫
    whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₉ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit R (R' ⊗ S') S) (assoc R (R' ⊗ S') S)) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₈₀ (R R' S S' : B) :
    (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

/-- `HLF₁₃₄` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₈ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₀ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₃₄_eq_HLL₃₀₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₄ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₄ cyclicShiftMirrorThetaHLL₃₀₈ cyclicShiftMirrorThetaHLSeg₁₇₈ cyclicShiftMirrorThetaHLSeg₁₇₉ cyclicShiftMirrorThetaHLSeg₁₈₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₁₃₄_eq_HLL₃₀₈_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₄ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₈ R R' S S' := by
  rw [thetaHLFMirror₁₃₄_eq_HLL₃₀₈]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₆ (R R' S S' : B) := whiskerRightIso (assocUnit R (R' ⊗ S') S) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₆x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ≪≫ whiskerRightIso (assocUnit R (R' ⊗ S') S) _

theorem thetaHLPairMirror₆₆_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₆ R R' S S' = cyclicShiftMirrorThetaHLPair₆₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The pentagonator against its full mate's full mate, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₅g (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₆₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₇₉_eq_HLF₁₃₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₉ cyclicShiftMirrorThetaHLF₁₃₅g cyclicShiftMirrorThetaHLPair₆₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 2. -/
def cyclicShiftMirrorThetaHLF₁₃₅ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      assoc R (R' ⊗ S') S ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLPair₆₆x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₅g_eq_HLF₁₃₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₅g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₅g cyclicShiftMirrorThetaHLF₁₃₅
  rw [thetaHLPairMirror₆₆_eq]

theorem thetaHLSegMirror₁₇₉_eq_HLF₁₃₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₅ R R' S S' := by
  rw [thetaHLSegMirror₁₇₉_eq_HLF₁₃₅g, thetaHLFMirror₁₃₅g_eq_HLF₁₃₅]

/-- `HLL₃₀₈` with `HLSeg₁₇₉` replaced by `HLF₁₃₅`. -/
def cyclicShiftMirrorThetaHLD₁₇₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₅ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₀ R R' S S') (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLLMirror₃₀₈_eq_HLD₁₇₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₀₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₀₈ cyclicShiftMirrorThetaHLD₁₇₄
  rw [thetaHLSegMirror₁₇₉_eq_HLF₁₃₅_d]

theorem thetaHLFMirror₁₃₄_eq_HLD₁₇₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₄ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₄ R R' S S' := by
  rw [thetaHLFMirror₁₃₄_eq_HLL₃₀₈_cut, thetaHLLMirror₃₀₈_eq_HLD₁₇₄]

/-- `HLD₁₇₃` with `HLF₁₃₄` replaced by `HLD₁₇₄`. -/
def cyclicShiftMirrorThetaHLD₁₇₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₇₄ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₃_eq_HLD₁₇₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₃ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₃ cyclicShiftMirrorThetaHLD₁₇₅
  rw [thetaHLFMirror₁₃₄_eq_HLD₁₇₄_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₇ (R R' S S' : B) := (assocUnit R (R' ⊗ S') S) ≪≫ ((assocUnit R (R' ⊗ S') S).symm)

theorem thetaHLPairCMirror₅₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₇ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The pentagonator against its full mate's full mate, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₆g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₇ R R' S S') ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLDMirror₁₇₄_eq_HLF₁₃₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₄ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₄ cyclicShiftMirrorThetaHLF₁₃₆g cyclicShiftMirrorThetaHLF₁₃₅ cyclicShiftMirrorThetaHLPair₆₆x cyclicShiftMirrorThetaHLSeg₁₈₀ cyclicShiftMirrorThetaHLPairC₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 2. -/
def cyclicShiftMirrorThetaHLF₁₃₆ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₆g_eq_HLF₁₃₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₆g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₆g cyclicShiftMirrorThetaHLF₁₃₆
  rw [thetaHLPairCMirror₅₇_eq]

theorem thetaHLDMirror₁₇₄_eq_HLF₁₃₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₄ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₆ R R' S S' := by
  rw [thetaHLDMirror₁₇₄_eq_HLF₁₃₆g, thetaHLFMirror₁₃₆g_eq_HLF₁₃₆]

/-- `HLD₁₇₅` with `HLD₁₇₄` replaced by `HLF₁₃₆`. -/
def cyclicShiftMirrorThetaHLD₁₇₆ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₅_eq_HLD₁₇₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₅ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₅ cyclicShiftMirrorThetaHLD₁₇₆
  rw [thetaHLDMirror₁₇₄_eq_HLF₁₃₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₈₁ (R R' S S' : B) :
    (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₀₉ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₈₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₇₆_eq_HLL₃₀₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₆ cyclicShiftMirrorThetaHLL₃₀₉ cyclicShiftMirrorThetaHLSeg₁₇₅ cyclicShiftMirrorThetaHLSeg₁₈₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₇₆_eq_HLL₃₀₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₆ R R' S S' = cyclicShiftMirrorThetaHLL₃₀₉ R R' S S' := by
  rw [thetaHLSegMirror₁₇₆_eq_HLL₃₀₉]

/-- `HLSeg₁₇₇` with `HLSeg₁₇₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₁₀ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLL₃₀₉ R R' S S') (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) ((assocUnit (R ⊗ R') S' S).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLSegMirror₁₇₇_eq_HLL₃₁₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₇₇ cyclicShiftMirrorThetaHLL₃₁₀
  rw [thetaHLSegMirror₁₇₆_eq_HLL₃₀₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₈₂ (R R' S S' : B) :
    (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      𝟙 (((R ⊗ R') ⊗ S') ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₁ R R' S S') (assocInv (R ⊗ R') S' S) ≪⊗≫
    (assocUnit (R ⊗ R') S' S).symm ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₁₁ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
