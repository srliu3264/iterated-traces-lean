import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fn

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 26 — (Θᵐ-head): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduceᵐ₀`, by one run of the chain engine — part 35

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB2, 2026-12-02; the mirror of the lower Region6fT27, hand CR's method and chain engine). Stage (v): `cyclicShiftMirrorThetaHeadE₁` (the head behind Frame₀ᵐ, r1ᵐ, r2ᵐ followed by Ωᵐ, in elementary cells) is compared with the steps r3ᵐ–r6ᵐ of the canonical reduction: the chain `cyclicShiftMirrorThetaHL₀ = HeadE₁ ≪≫ Step6ᵐ⁻¹ ≪≫ Step5ᵐ⁻¹ ≪≫ Step4ᵐ⁻¹ ≪≫ Step3ᵐ⁻¹` on the mirror `Word₀₂` is reduced to the identity. Bricks: **KYB′#2ᵐ** `braid_killR_through_yangBaxter_second_eq_tensorLeft R S S' R'` (the head's Yang–Baxter `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S' S R)` with the kill of `ν_{S,S'}` becomes r3ᵐ's `tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm` with the kill in the slot `R' ⊗ (R ⊗ −)`), **SL-L** `whiskerLeftEquivCounit_nested_eq R' R (syllepsis S S')` (that kill is the block kill in the slot `(R' ⊗ R) ⊗ −`), **FNᵐ** `braid_kill_through_interchange_right_eq S S' R' R` read from right to left (the head's far move `braidInterchange R' S' R S` with the block kill becomes r4ᵐ's `(braidInterchange R' S R S')⁻¹` with the block kill in the slot `(R ⊗ R') ⊗ −`), **SL-L** at `(R, R')` on the inverse of r5ᵐ's kill. Everything else is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer, except the last twelve cells — `pentRev R R' S' S` of the head against r5ᵐ's, the pentagonator against the full mate of its full mate — where `(pentagonator R R' S' S)⁻¹` is first moved in front and the three counits of the frame are slid across the letters it makes. `cyclicShiftMirrorReduce₀Step6` ends at the def `cyclicShiftMirrorMinWord`; its copy `cyclicShiftMirrorThetaStep6E` has the seven letters in its type (`reduce₀Step6Mirror_eq_E`, by `rfl`). Result: `headE₁Mirror_eq_steps`; **`thetaHeadMirror_eq_reduce₀`** follows in the head module Region6fT26. Written by the engine (`local/lsptree/Scratch/G1/BB2/eng/gen_mh4.py`).

This module:
* reduction step 3: slide (whiskerRightEquivCounit (assocCounit R R' S') S).symm before, then cancel; cancel (pentagonator R R' S' S).symm with step 4 (right, 1 runs)
* reduction step 4: cancel assocUnit R R' (S' ⊗ S) with step 3 (right, 1 runs)
* reduction step 5: cancel assocUnit (R ⊗ R') S' S with step 2 (right, 1 runs)
* reduction step 6: cancel whiskerRightEquivUnit (assocUnit R R' S') S with step 1 (right, 0 runs)

Continued in Region6fT26fp.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₁₀_eq_HLL₃₁₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₁₀ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₁₀ cyclicShiftMirrorThetaHLL₃₁₁ cyclicShiftMirrorThetaHLL₃₀₉ cyclicShiftMirrorThetaHLSeg₁₈₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₇₇_eq_HLL₃₁₁_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₇₇ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₁ R R' S S' := by
  rw [thetaHLSegMirror₁₇₇_eq_HLL₃₁₀, thetaHLLMirror₃₁₀_eq_HLL₃₁₁]

/-- `HLF₁₃₆` with `HLSeg₁₇₇` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₁₂ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₃₁₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₆_eq_HLL₃₁₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₆ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₆ cyclicShiftMirrorThetaHLL₃₁₂
  rw [thetaHLSegMirror₁₇₇_eq_HLL₃₁₁_cut]

/-- The pentagonator against its full mate's full mate, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₇g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (λ_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪≫ (ρ_ ((assoc R R' S' ⊗ₘ 𝟙 S))).symm ≪≫ whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S)) ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) ≪≫ (α_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ((assocInv R R' S' ⊗ₘ 𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S))).symm) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₁₂_eq_HLF₁₃₇g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₁₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₇g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₁₂ cyclicShiftMirrorThetaHLF₁₃₇g cyclicShiftMirrorThetaHLL₃₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 3. -/
def cyclicShiftMirrorThetaHLF₁₃₇ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₇₈ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₇g_eq_HLF₁₃₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₇g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₇g cyclicShiftMirrorThetaHLF₁₃₇
  rw [show λ_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ≪≫ (ρ_ ((assoc R R' S' ⊗ₘ 𝟙 S))).symm ≪≫ whiskerLeftIso ((assoc R R' S' ⊗ₘ 𝟙 S)) ((whiskerRightEquivCounit (assocCounit R R' S') S).symm) ≪≫ (α_ ((assoc R R' S' ⊗ₘ 𝟙 S)) ((assocInv R R' S' ⊗ₘ 𝟙 S)) ((assoc R R' S' ⊗ₘ 𝟙 S))).symm = whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) ((assoc R R' S' ⊗ₘ 𝟙 S)) from (whiskerRightIso_unit_eq_of_triangle (whiskerRightEquivUnit (assocUnit R R' S') S) (whiskerRightEquivCounit (assocCounit R R' S') S) (whiskerRightEquiv_assocUnit_assocCounit_left R R' S' S)).symm]

theorem thetaHLFMirror₁₃₆_eq_HLF₁₃₇_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₆ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₇ R R' S S' := by
  rw [thetaHLFMirror₁₃₆_eq_HLL₃₁₂, thetaHLLMirror₃₁₂_eq_HLF₁₃₇g, thetaHLFMirror₁₃₇g_eq_HLF₁₃₇]

/-- `HLD₁₇₆` with `HLF₁₃₆` replaced by `HLF₁₃₇`. -/
def cyclicShiftMirrorThetaHLD₁₇₇ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₇ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₆_eq_HLD₁₇₇ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₆ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₇ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₆ cyclicShiftMirrorThetaHLD₁₇₇
  rw [thetaHLFMirror₁₃₆_eq_HLF₁₃₇_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₇ (R R' S S' : B) := whiskerLeftIso _ ((pentagonator R R' S' S).symm) ≪≫ whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₇x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) _ ≪≫ whiskerLeftIso _ ((pentagonator R R' S' S).symm)

theorem thetaHLPairMirror₆₇_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₇ R R' S S' = cyclicShiftMirrorThetaHLPair₆₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The pentagonator against its full mate's full mate, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₈g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₇ R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₃₇_eq_HLF₁₃₈g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₈g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₇ cyclicShiftMirrorThetaHLF₁₃₈g cyclicShiftMirrorThetaHLSeg₁₇₈ cyclicShiftMirrorThetaHLPair₆₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 3. -/
def cyclicShiftMirrorThetaHLF₁₃₈ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₇x R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₈g_eq_HLF₁₃₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₈g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₈g cyclicShiftMirrorThetaHLF₁₃₈
  rw [thetaHLPairMirror₆₇_eq]

theorem thetaHLFMirror₁₃₇_eq_HLF₁₃₈_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₇ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₈ R R' S S' := by
  rw [thetaHLFMirror₁₃₇_eq_HLF₁₃₈g, thetaHLFMirror₁₃₈g_eq_HLF₁₃₈]

/-- `HLD₁₇₇` with `HLF₁₃₇` replaced by `HLF₁₃₈`. -/
def cyclicShiftMirrorThetaHLD₁₇₈ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₈ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₇_eq_HLD₁₇₈ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₇ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₈ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₇ cyclicShiftMirrorThetaHLD₁₇₈
  rw [thetaHLFMirror₁₃₇_eq_HLF₁₃₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftMirrorThetaHLSeg₁₈₃ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      𝟙 (((R ⊗ R') ⊗ S') ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso ((assocUnit R R' (S' ⊗ S)).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    (assocUnit (R ⊗ R') S' S).symm ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₁₃ (R R' S S' : B) :
    (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≅
      𝟙 (((R ⊗ R') ⊗ S') ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R R' S' S) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    cyclicShiftMirrorThetaHLSeg₁₈₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSegMirror₁₈₂_eq_HLL₃₁₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLSeg₁₈₂ cyclicShiftMirrorThetaHLL₃₁₃ cyclicShiftMirrorThetaHLSeg₁₈₁ cyclicShiftMirrorThetaHLSeg₁₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSegMirror₁₈₂_eq_HLL₃₁₃_cut (R R' S S' : B) : cyclicShiftMirrorThetaHLSeg₁₈₂ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₃ R R' S S' := by
  rw [thetaHLSegMirror₁₈₂_eq_HLL₃₁₃]

/-- `HLF₁₃₈` with `HLSeg₁₈₂` cut into segments. -/
def cyclicShiftMirrorThetaHLL₃₁₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₇x R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLL₃₁₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₈_eq_HLL₃₁₄ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₈ R R' S S' = cyclicShiftMirrorThetaHLL₃₁₄ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₈ cyclicShiftMirrorThetaHLL₃₁₄
  rw [thetaHLSegMirror₁₈₂_eq_HLL₃₁₃_cut]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₈ (R R' S S' : B) := ((pentagonator R R' S' S).symm) ≪≫ (pentagonator R R' S' S)

theorem thetaHLPairCMirror₅₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The pentagonator against its full mate's full mate, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₃₉g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₈ R R' S S') (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLLMirror₃₁₄_eq_HLF₁₃₉g (R R' S S' : B) : cyclicShiftMirrorThetaHLL₃₁₄ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₉g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLL₃₁₄ cyclicShiftMirrorThetaHLF₁₃₉g cyclicShiftMirrorThetaHLPair₆₇x cyclicShiftMirrorThetaHLL₃₁₃ cyclicShiftMirrorThetaHLPairC₅₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 3. -/
def cyclicShiftMirrorThetaHLF₁₃₉ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S) ≫ assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (assoc (R ⊗ R') S' S ≫ assoc R R' (S' ⊗ S))) (assocInv R R' (S' ⊗ S) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₃₉g_eq_HLF₁₃₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₉g R R' S S' = cyclicShiftMirrorThetaHLF₁₃₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₉g cyclicShiftMirrorThetaHLF₁₃₉
  rw [thetaHLPairCMirror₅₈_eq]

theorem thetaHLFMirror₁₃₈_eq_HLF₁₃₉_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₈ R R' S S' = cyclicShiftMirrorThetaHLF₁₃₉ R R' S S' := by
  rw [thetaHLFMirror₁₃₈_eq_HLL₃₁₄, thetaHLLMirror₃₁₄_eq_HLF₁₃₉g, thetaHLFMirror₁₃₉g_eq_HLF₁₃₉]

/-- `HLD₁₇₈` with `HLF₁₃₈` replaced by `HLF₁₃₉`. -/
def cyclicShiftMirrorThetaHLD₁₇₉ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₃₉ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₈_eq_HLD₁₇₉ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₈ R R' S S' = cyclicShiftMirrorThetaHLD₁₇₉ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₈ cyclicShiftMirrorThetaHLD₁₇₉
  rw [thetaHLFMirror₁₃₈_eq_HLF₁₃₉_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₈ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc (R ⊗ R') S' S) (assocUnit R R' (S' ⊗ S))) ≪≫ whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₈x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc (R ⊗ R') S' S) (assocUnit R R' (S' ⊗ S)))

theorem thetaHLPairMirror₆₈_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₈ R R' S S' = cyclicShiftMirrorThetaHLPair₆₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The pentagonator against its full mate's full mate, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₄₀g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R ⊗ R') S' S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₈ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₃₉_eq_HLF₁₄₀g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₀g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₃₉ cyclicShiftMirrorThetaHLF₁₄₀g cyclicShiftMirrorThetaHLSeg₁₆₇ cyclicShiftMirrorThetaHLPair₆₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 4. -/
def cyclicShiftMirrorThetaHLF₁₄₀ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R ⊗ R') S' S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₈x R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLSeg₁₈₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₄₀g_eq_HLF₁₄₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₀g R R' S S' = cyclicShiftMirrorThetaHLF₁₄₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₀g cyclicShiftMirrorThetaHLF₁₄₀
  rw [thetaHLPairMirror₆₈_eq]

theorem thetaHLFMirror₁₃₉_eq_HLF₁₄₀_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₃₉ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₀ R R' S S' := by
  rw [thetaHLFMirror₁₃₉_eq_HLF₁₄₀g, thetaHLFMirror₁₄₀g_eq_HLF₁₄₀]

/-- `HLD₁₇₉` with `HLF₁₃₉` replaced by `HLF₁₄₀`. -/
def cyclicShiftMirrorThetaHLD₁₈₀ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₄₀ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₇₉_eq_HLD₁₈₀ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₇₉ R R' S S' = cyclicShiftMirrorThetaHLD₁₈₀ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₇₉ cyclicShiftMirrorThetaHLD₁₈₀
  rw [thetaHLFMirror₁₃₉_eq_HLF₁₄₀_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₅₉ (R R' S S' : B) := (assocUnit R R' (S' ⊗ S)) ≪≫ ((assocUnit R R' (S' ⊗ S)).symm)

theorem thetaHLPairCMirror₅₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₅₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The pentagonator against its full mate's full mate, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₄₁g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R ⊗ R') S' S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) (assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₅₉ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₄₀_eq_HLF₁₄₁g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₁g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₀ cyclicShiftMirrorThetaHLF₁₄₁g cyclicShiftMirrorThetaHLPair₆₈x cyclicShiftMirrorThetaHLSeg₁₈₃ cyclicShiftMirrorThetaHLPairC₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 4. -/
def cyclicShiftMirrorThetaHLF₁₄₁ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (assocUnit (R ⊗ R') S' S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) (assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₄₁g_eq_HLF₁₄₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₁g R R' S S' = cyclicShiftMirrorThetaHLF₁₄₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₁g cyclicShiftMirrorThetaHLF₁₄₁
  rw [thetaHLPairCMirror₅₉_eq]

theorem thetaHLFMirror₁₄₀_eq_HLF₁₄₁_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₀ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₁ R R' S S' := by
  rw [thetaHLFMirror₁₄₀_eq_HLF₁₄₁g, thetaHLFMirror₁₄₁g_eq_HLF₁₄₁]

/-- `HLD₁₈₀` with `HLF₁₄₀` replaced by `HLF₁₄₁`. -/
def cyclicShiftMirrorThetaHLD₁₈₁ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₄₁ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₈₀_eq_HLD₁₈₁ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₈₀ R R' S S' = cyclicShiftMirrorThetaHLD₁₈₁ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₈₀ cyclicShiftMirrorThetaHLD₁₈₁
  rw [thetaHLFMirror₁₄₀_eq_HLF₁₄₁_d]

/-- Exchange pair (before). -/
def cyclicShiftMirrorThetaHLPair₆₉ (R R' S S' : B) := whiskerLeftIso _ (assocUnit (R ⊗ R') S' S) ≪≫ whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) _

/-- Exchange pair (after). -/
def cyclicShiftMirrorThetaHLPair₆₉x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) _ ≪≫ whiskerLeftIso _ (assocUnit (R ⊗ R') S' S)

theorem thetaHLPairMirror₆₉_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPair₆₉ R R' S S' = cyclicShiftMirrorThetaHLPair₆₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The pentagonator against its full mate's full mate, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₄₂g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₉ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₄₁_eq_HLF₁₄₂g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₂g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₁ cyclicShiftMirrorThetaHLF₁₄₂g cyclicShiftMirrorThetaHLPair₆₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 5. -/
def cyclicShiftMirrorThetaHLF₁₄₂ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPair₆₉x R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₄₂g_eq_HLF₁₄₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₂g R R' S S' = cyclicShiftMirrorThetaHLF₁₄₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₂g cyclicShiftMirrorThetaHLF₁₄₂
  rw [thetaHLPairMirror₆₉_eq]

theorem thetaHLFMirror₁₄₁_eq_HLF₁₄₂_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₁ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₂ R R' S S' := by
  rw [thetaHLFMirror₁₄₁_eq_HLF₁₄₂g, thetaHLFMirror₁₄₂g_eq_HLF₁₄₂]

/-- `HLD₁₈₁` with `HLF₁₄₁` replaced by `HLF₁₄₂`. -/
def cyclicShiftMirrorThetaHLD₁₈₂ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₄₂ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₈₁_eq_HLD₁₈₂ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₈₁ R R' S S' = cyclicShiftMirrorThetaHLD₁₈₂ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₈₁ cyclicShiftMirrorThetaHLD₁₈₂
  rw [thetaHLFMirror₁₄₁_eq_HLF₁₄₂_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₆₀ (R R' S S' : B) := (assocUnit (R ⊗ R') S' S) ≪≫ ((assocUnit (R ⊗ R') S' S).symm)

theorem thetaHLPairCMirror₆₀_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₆₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The pentagonator against its full mate's full mate, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₄₃g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₆₀ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₄₂_eq_HLF₁₄₃g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₃g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₂ cyclicShiftMirrorThetaHLF₁₄₃g cyclicShiftMirrorThetaHLPair₆₉x cyclicShiftMirrorThetaHLPairC₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 5. -/
def cyclicShiftMirrorThetaHLF₁₄₃ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R R' S') S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R R' S') S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S))) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

theorem thetaHLFMirror₁₄₃g_eq_HLF₁₄₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₃g R R' S S' = cyclicShiftMirrorThetaHLF₁₄₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₃g cyclicShiftMirrorThetaHLF₁₄₃
  rw [thetaHLPairCMirror₆₀_eq]

theorem thetaHLFMirror₁₄₂_eq_HLF₁₄₃_d (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₂ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₃ R R' S S' := by
  rw [thetaHLFMirror₁₄₂_eq_HLF₁₄₃g, thetaHLFMirror₁₄₃g_eq_HLF₁₄₃]

/-- `HLD₁₈₂` with `HLF₁₄₂` replaced by `HLF₁₄₃`. -/
def cyclicShiftMirrorThetaHLD₁₈₃ (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅
      cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLF₁₄₃ R R' S S') ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem thetaHLDMirror₁₈₂_eq_HLD₁₈₃ (R R' S S' : B) : cyclicShiftMirrorThetaHLD₁₈₂ R R' S S' = cyclicShiftMirrorThetaHLD₁₈₃ R R' S S' := by
  unfold cyclicShiftMirrorThetaHLD₁₈₂ cyclicShiftMirrorThetaHLD₁₈₃
  rw [thetaHLFMirror₁₄₂_eq_HLF₁₄₃_d]

/-- An inverse pair. -/
def cyclicShiftMirrorThetaHLPairC₆₁ (R R' S S' : B) := (whiskerRightEquivUnit (assocUnit R R' S') S) ≪≫ ((whiskerRightEquivUnit (assocUnit R R' S') S).symm)

theorem thetaHLPairCMirror₆₁_eq (R R' S S' : B) : cyclicShiftMirrorThetaHLPairC₆₁ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The pentagonator against its full mate's full mate, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftMirrorThetaHLF₁₄₄g (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorThetaHLPairC₆₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLFMirror₁₄₃_eq_HLF₁₄₄g (R R' S S' : B) : cyclicShiftMirrorThetaHLF₁₄₃ R R' S S' = cyclicShiftMirrorThetaHLF₁₄₄g R R' S S' := by
  unfold cyclicShiftMirrorThetaHLF₁₄₃ cyclicShiftMirrorThetaHLF₁₄₄g cyclicShiftMirrorThetaHLPairC₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The pentagonator against its full mate's full mate, reduction step 6. -/
def cyclicShiftMirrorThetaHLF₁₄₄ (R R' S S' : B) :
    (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≅
      (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
