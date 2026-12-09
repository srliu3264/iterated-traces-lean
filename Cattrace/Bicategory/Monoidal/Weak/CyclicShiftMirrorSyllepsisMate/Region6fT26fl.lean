import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fk

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 32

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 27: slide (assocCounit (R ⊗ R') S' S).symm after, then cancel; cancel (assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm with step 14 (right, 1 runs)
* reduction step 28: cancel assocUnit (R' ⊗ R) S' S with step 13 (right, 1 runs)
* the last twelve cells: `pentRev R R' S' S` of the head against r5ᵐ's — the full mate of the full mate of the pentagonator. `(pentagonator R R' S' S)⁻¹` is moved in front, the three counits of the frame are slid across the letters it makes (triangle identities), and the rest cancels

Continued in Region6fT26fm.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- After FNᵐ and SL-L, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₁g (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₄ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₀_eq_HLF₁₂₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₀ cyclicShiftMirrorThetaHLF₁₂₁g cyclicShiftMirrorThetaHLPair₅₉x cyclicShiftMirrorThetaHLPairC₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 27. -/
def cyclicShiftMirrorThetaHLF₁₂₁ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₁g_eq_HLF₁₂₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₁g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₁g cyclicShiftMirrorThetaHLF₁₂₁
  rw [thetaHLPairCMirror₅₄_eq]

theorem thetaHLFMirror₁₂₀_eq_HLF₁₂₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₁ R R' S S' := by
  rw [thetaHLFMirror₁₂₀_eq_HLF₁₂₁g, thetaHLFMirror₁₂₁g_eq_HLF₁₂₁]

/-- `HLD₁₅₅` with `HLF₁₂₀` replaced by `HLF₁₂₁`. -/
def cyclicShiftMirrorThetaHLD₁₅₇ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLF₁₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₅_eq_HLD₁₅₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₅ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₅ cyclicShiftMirrorThetaHLD₁₅₇
  rw [thetaHLFMirror₁₂₀_eq_HLF₁₂₁_d]

/-- `HLD₁₅₆` with `HLD₁₅₅` replaced by `HLD₁₅₇`. -/
def cyclicShiftMirrorThetaHLD₁₅₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLD₁₅₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₆_eq_HLD₁₅₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₆ cyclicShiftMirrorThetaHLD₁₅₈
  rw [thetaHLDMirror₁₅₅_eq_HLD₁₅₇]

/-- `HLF₁₂₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₇ (R R' S S' : B) :
    assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₁_eq_HLL₂₈₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₁ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₁ cyclicShiftMirrorThetaHLL₂₈₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₁₂₁_eq_HLL₂₈₇_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₁ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₇ R R' S S' := by
  rw [thetaHLFMirror₁₂₁_eq_HLL₂₈₇]

/-- `HLD₁₅₇` with `HLF₁₂₁` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₈ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorThetaHLL₂₈₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₇_eq_HLL₂₈₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₇ R R' S S' = cyclicShiftMirrorThetaHLL₂₈₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₇ cyclicShiftMirrorThetaHLL₂₈₈
  rw [thetaHLFMirror₁₂₁_eq_HLL₂₈₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₀ (R R' S S' : B) := whiskerRightIso (assocUnit (R' ⊗ R) S' S) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₀x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S')) ≪≫ whiskerRightIso (assocUnit (R' ⊗ R) S' S) _

theorem thetaHLPairMirror₆₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₀ R R' S S' = cyclicShiftMirrorThetaHLPair₆₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₂g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₀ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₈₈_eq_HLF₁₂₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₈₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₈₈ cyclicShiftMirrorThetaHLF₁₂₂g cyclicShiftMirrorThetaHLL₂₈₇ cyclicShiftMirrorThetaHLPair₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 28. -/
def cyclicShiftMirrorThetaHLF₁₂₂ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₀x R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₂g_eq_HLF₁₂₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₂g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₂g cyclicShiftMirrorThetaHLF₁₂₂
  rw [thetaHLPairMirror₆₀_eq]

theorem thetaHLDMirror₁₅₇_eq_HLF₁₂₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₂ R R' S S' := by
  rw [thetaHLDMirror₁₅₇_eq_HLL₂₈₈, thetaHLLMirror₂₈₈_eq_HLF₁₂₂g, thetaHLFMirror₁₂₂g_eq_HLF₁₂₂]

/-- `HLD₁₅₈` with `HLD₁₅₇` replaced by `HLF₁₂₂`. -/
def cyclicShiftMirrorThetaHLD₁₅₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₈_eq_HLD₁₅₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₅₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₈ cyclicShiftMirrorThetaHLD₁₅₉
  rw [thetaHLDMirror₁₅₇_eq_HLF₁₂₂_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₁ (R R' S S' : B) := whiskerRightIso (assocUnit (R' ⊗ R) S' S) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₁x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S')) ≪≫ whiskerRightIso (assocUnit (R' ⊗ R) S' S) _

theorem thetaHLPairMirror₆₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₁ R R' S S' = cyclicShiftMirrorThetaHLPair₆₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FNᵐ and SL-L, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₃g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₂_eq_HLF₁₂₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₂ cyclicShiftMirrorThetaHLF₁₂₃g cyclicShiftMirrorThetaHLPair₆₀x cyclicShiftMirrorThetaHLPair₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 28. -/
def cyclicShiftMirrorThetaHLF₁₂₃ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₆₁x R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₃g_eq_HLF₁₂₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₃g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₃g cyclicShiftMirrorThetaHLF₁₂₃
  rw [thetaHLPairMirror₆₁_eq]

theorem thetaHLFMirror₁₂₂_eq_HLF₁₂₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₃ R R' S S' := by
  rw [thetaHLFMirror₁₂₂_eq_HLF₁₂₃g, thetaHLFMirror₁₂₃g_eq_HLF₁₂₃]

/-- `HLD₁₅₉` with `HLF₁₂₂` replaced by `HLF₁₂₃`. -/
def cyclicShiftMirrorThetaHLD₁₆₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₃ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₅₉_eq_HLD₁₆₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₅₉ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₅₉ cyclicShiftMirrorThetaHLD₁₆₀
  rw [thetaHLFMirror₁₂₂_eq_HLF₁₂₃_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₅ (R R' S S' : B) := (assocUnit (R' ⊗ R) S' S) ≪≫ ((assocUnit (R' ⊗ R) S' S).symm)

theorem thetaHLPairCMirror₅₅_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FNᵐ and SL-L, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₄g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₅ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₃_eq_HLF₁₂₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₃ cyclicShiftMirrorThetaHLF₁₂₄g cyclicShiftMirrorThetaHLPair₆₁x cyclicShiftMirrorThetaHLPairC₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FNᵐ and SL-L, reduction step 28. -/
def cyclicShiftMirrorThetaHLF₁₂₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₅₈Y R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (𝟙 _)) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₄g_eq_HLF₁₂₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₄g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₄g cyclicShiftMirrorThetaHLF₁₂₄
  rw [thetaHLPairCMirror₅₅_eq]

theorem thetaHLFMirror₁₂₃_eq_HLF₁₂₄_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₄ R R' S S' := by
  rw [thetaHLFMirror₁₂₃_eq_HLF₁₂₄g, thetaHLFMirror₁₂₄g_eq_HLF₁₂₄]

/-- `HLD₁₆₀` with `HLF₁₂₃` replaced by `HLF₁₂₄`. -/
def cyclicShiftMirrorThetaHLD₁₆₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₄ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₀_eq_HLD₁₆₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₀ cyclicShiftMirrorThetaHLD₁₆₁
  rw [thetaHLFMirror₁₂₃_eq_HLF₁₂₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₇ (R R' S S' : B) :
    𝟙 (((R ⊗ R') ⊗ S') ⊗ S) ≅
      assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    assocUnit (R ⊗ R') S' S ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso (assocUnit R R' (S' ⊗ S)) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₈ (R R' S S' : B) :
    𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) ≅
      (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftEquivCounit R (assocCounit R' S' S)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (pentagonator R R' S' S) ≪⊗≫
    Iso.refl _

/-- `HLPair₅₈Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₈₉ (R R' S S' : B) :
    𝟙 (((R ⊗ R') ⊗ S') ⊗ S) ≅
      assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPairMirror₅₈Y_eq_HLL₂₈₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₈Y R R' S S' = cyclicShiftMirrorThetaHLL₂₈₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLPair₅₈Y cyclicShiftMirrorThetaHLL₂₈₉ cyclicShiftMirrorThetaHLSeg₁₆₇ cyclicShiftMirrorThetaHLSeg₁₆₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPairMirror₅₈Y_eq_HLL₂₈₉_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₅₈Y R R' S S' = cyclicShiftMirrorThetaHLL₂₈₉ R R' S S' := by
  rw [thetaHLPairMirror₅₈Y_eq_HLL₂₈₉]

/-- `HLF₁₂₄` with `HLPair₅₈Y` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₀ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₂₈₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLSeg₁₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (𝟙 _)) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₄_eq_HLL₂₉₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₄ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₄ cyclicShiftMirrorThetaHLL₂₉₀
  rw [thetaHLPairMirror₅₈Y_eq_HLL₂₈₉_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftMirrorThetaHLPair₆₂X (R R' S S' : B) :
    assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      𝟙 (R ⊗ (R' ⊗ (S' ⊗ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₆₅ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₂ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₆₂X R R' S S') ≪≫ whiskerRightIso ((pentagonator R R' S' S).symm) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₂x (R R' S S' : B) := whiskerRightIso ((pentagonator R R' S' S).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftMirrorThetaHLPair₆₂X R R' S S')

theorem thetaHLPairMirror₆₂_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₂ R R' S S' = cyclicShiftMirrorThetaHLPair₆₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- `(pentagonator R R' S' S)⁻¹` moved in front, behind the two units that make its source — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₅g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₆₂ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₂₉₀_eq_HLF₁₂₅g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₂₉₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₅g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₂₉₀ cyclicShiftMirrorThetaHLF₁₂₅g cyclicShiftMirrorThetaHLL₂₈₉ cyclicShiftMirrorThetaHLSeg₁₆₈ cyclicShiftMirrorThetaHLSeg₁₆₆ cyclicShiftMirrorThetaHLPair₆₂ cyclicShiftMirrorThetaHLPair₆₂X cyclicShiftMirrorThetaHLSeg₁₆₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `(pentagonator R R' S' S)⁻¹` moved in front, behind the two units that make its source. -/
def cyclicShiftMirrorThetaHLF₁₂₅ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (cyclicShiftMirrorThetaHLPair₆₂x R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₅g_eq_HLF₁₂₅ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₅g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₅ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₅g cyclicShiftMirrorThetaHLF₁₂₅
  rw [thetaHLPairMirror₆₂_eq]

theorem thetaHLFMirror₁₂₄_eq_HLF₁₂₅_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₄ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₅ R R' S S' := by
  rw [thetaHLFMirror₁₂₄_eq_HLL₂₉₀, thetaHLLMirror₂₉₀_eq_HLF₁₂₅g, thetaHLFMirror₁₂₅g_eq_HLF₁₂₅]

/-- `HLD₁₆₁` with `HLF₁₂₄` replaced by `HLF₁₂₅`. -/
def cyclicShiftMirrorThetaHLD₁₆₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₅ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₁_eq_HLD₁₆₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₁ cyclicShiftMirrorThetaHLD₁₆₂
  rw [thetaHLFMirror₁₂₄_eq_HLF₁₂₅_d]

/-- The counit of `R ⊗ a_{R',S',S}` slid across the letter made by `(pentagonator R R' S' S)⁻¹` — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₂₆g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (α_ ((𝟙 R ⊗ₘ assoc R' S' S)) ((𝟙 R ⊗ₘ assocInv R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S)) (whiskerLeftEquivCounit R (assocCounit R' S' S)) ≪≫ ρ_ ((𝟙 R ⊗ₘ assoc R' S' S)) ≪≫ (λ_ ((𝟙 R ⊗ₘ assoc R' S' S))).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₅_eq_HLF₁₂₆g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₅ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₆g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₅ cyclicShiftMirrorThetaHLF₁₂₆g cyclicShiftMirrorThetaHLPair₆₂x cyclicShiftMirrorThetaHLPair₆₂X cyclicShiftMirrorThetaHLSeg₁₆₅ cyclicShiftMirrorThetaHKSeg₁₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The counit of `R ⊗ a_{R',S',S}` slid across the letter made by `(pentagonator R R' S' S)⁻¹`. -/
def cyclicShiftMirrorThetaHLF₁₂₆ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₂₆g_eq_HLF₁₂₆ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₆g R R' S S' = cyclicShiftMirrorThetaHLF₁₂₆ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₆g cyclicShiftMirrorThetaHLF₁₂₆
  rw [show α_ ((𝟙 R ⊗ₘ assoc R' S' S)) ((𝟙 R ⊗ₘ assocInv R' S' S)) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S)) (whiskerLeftEquivCounit R (assocCounit R' S' S)) ≪≫ ρ_ ((𝟙 R ⊗ₘ assoc R' S' S)) ≪≫ (λ_ ((𝟙 R ⊗ₘ assoc R' S' S))).symm = whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S)) from (whiskerRightIso_unit_symm_eq_of_triangle (whiskerLeftEquivUnit R (assocUnit R' S' S)) (whiskerLeftEquivCounit R (assocCounit R' S' S)) (whiskerLeftEquiv_assocUnit_assocCounit_left R R' S' S)).symm]

theorem thetaHLFMirror₁₂₅_eq_HLF₁₂₆_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₅ R R' S S' = cyclicShiftMirrorThetaHLF₁₂₆ R R' S S' := by
  rw [thetaHLFMirror₁₂₅_eq_HLF₁₂₆g, thetaHLFMirror₁₂₆g_eq_HLF₁₂₆]

/-- `HLD₁₆₂` with `HLF₁₂₅` replaced by `HLF₁₂₆`. -/
def cyclicShiftMirrorThetaHLD₁₆₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₂₆ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₆₂_eq_HLD₁₆₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₆₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₆₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₆₂ cyclicShiftMirrorThetaHLD₁₆₃
  rw [thetaHLFMirror₁₂₅_eq_HLF₁₂₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₆₉ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R R' S' S).symm) (assocInv R R' (S' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₈ R R' S S') (assocInv R R' (S' ⊗ S))) ≪⊗≫
    whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ((assocUnit R R' (S' ⊗ S)).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₇₀ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso (cyclicShiftMirrorThetaHKSeg₁₆₀ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit R' S' S)).symm) ((𝟙 R ⊗ₘ assoc R' S' S)) ≪⊗≫
    Iso.refl _

/-- `HLF₁₂₆` cut into segments. -/
def cyclicShiftMirrorThetaHLL₂₉₁ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (cyclicShiftMirrorThetaHLSeg₁₇₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₂₆_eq_HLL₂₉₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₂₆ cyclicShiftMirrorThetaHLL₂₉₁ cyclicShiftMirrorThetaHLSeg₁₆₉ cyclicShiftMirrorThetaHLSeg₁₇₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLFMirror₁₂₆_eq_HLL₂₉₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₂₆ R R' S S' = cyclicShiftMirrorThetaHLL₂₉₁ R R' S S' := by
  rw [thetaHLFMirror₁₂₆_eq_HLL₂₉₁]

end BraidedMonoidalBicategory
end Cattrace
