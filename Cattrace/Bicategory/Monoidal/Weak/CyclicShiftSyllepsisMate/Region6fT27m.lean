import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27l

/-!
# Region 6f, Θ-half, Stage 3, part 27 — the head against r3–r6: `thetaHead_eq_reduce₀` — part 13 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H5–H8). `cyclicShiftThetaHeadE₁` (Region6fT26p: the head behind r1, r2 followed by Ω, in elementary cells) is compared with the steps r3–r6 of the canonical reduction: the chain `cyclicShiftThetaHL₀ = HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` on `Word₀₂` is reduced to the identity. Bricks: **KYB′#2** `braid_kill_through_yangBaxter_second_eq_tensorRight R S S' R'` (the head's Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'` with the kill of `ν_{S',S}` becomes r3's `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` with the kill in the slot `(− ⊗ R) ⊗ R'`; H5), **SL-R** `whiskerRightEquivCounit_nested_eq (syllepsis S' S) R R'` (that kill is the block kill in the slot `− ⊗ (R ⊗ R')`), **FN#2** `braid_kill_through_interchange_left_eq S' S R R'` (the head's far move `(braidInterchange S R S' R')⁻¹` with the block kill becomes r4's `braidInterchange S' R S R'` with the block kill in the slot `− ⊗ (R' ⊗ R)`; H7), **SL-R** at `(R', R)` on the inverse of r5's kill. Everything else — H6 (the far move past r3's Yang–Baxter) and H8 (Ω and the frames against r6: the pentagonators `R S' S R'`, `S' R S R'`, `S' S R R'`, and against r5, r4, r3: `S S' R' R`, `S S' R R'`, `S R S' R'`) — is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer. `cyclicShiftReduce₀Step6` ends at the def `cyclicShiftMinWord`; its copy `cyclicShiftThetaStep6E` has the seven letters in its type (`reduce₀Step6_eq_E`, by `rfl`). Result: **`thetaHead_eq_reduce₀`**. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h7.py`).

This module:
* reduction step 15: cancel tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R' with step 23 (right, 1 runs)
* reduction step 16: cancel tensorIdLeft S S' (braid R R') with step 19 (right, 1 runs)
* reduction step 17: exchange blocks [6,11) and [11,12) (L) to enable a cancellation
* reduction step 18: slide assocUnit S S' (R' ⊗ R) after, then cancel; cancel (assocNat (𝟙 S) (𝟙 S') (braid R R')).symm with step 18 (right, 1 runs)

Continued in Region6fT27n.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₁₀_eq_HLF₇₉g (R R' S S' : B) : cyclicShiftThetaHLL₂₁₀ R R' S S' = cyclicShiftThetaHLF₇₉g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₁₀ cyclicShiftThetaHLF₇₉g cyclicShiftThetaHLPair₃₉x cyclicShiftThetaHLL₂₀₉ cyclicShiftThetaHLPairC₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 15. -/
def cyclicShiftThetaHLF₇₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₃₉Y R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (Iso.refl (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R'))) ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₇₉g_eq_HLF₇₉ (R R' S S' : B) : cyclicShiftThetaHLF₇₉g R R' S S' = cyclicShiftThetaHLF₇₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₇₉g cyclicShiftThetaHLF₇₉
  rw [thetaHLPairC₃₄_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₁ (R R' S S' : B) :
    (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator S S' R R') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R') ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₈₄` cut into segments. -/
def cyclicShiftThetaHLL₂₁₁ (R R' S S' : B) :
    (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₂₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R') (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₈₄_eq_HLL₂₁₁ (R R' S S' : B) : cyclicShiftThetaHLSeg₈₄ R R' S S' = cyclicShiftThetaHLL₂₁₁ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₈₄ cyclicShiftThetaHLL₂₁₁ cyclicShiftThetaHLSeg₁₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₈₄_eq_HLL₂₁₁_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₈₄ R R' S S' = cyclicShiftThetaHLL₂₁₁ R R' S S' := by
  rw [thetaHLSeg₈₄_eq_HLL₂₁₁]

/-- `HLSeg₉₉` with `HLSeg₈₄` cut into segments. -/
def cyclicShiftThetaHLL₂₁₂ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R) R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₁₁ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₈₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₉₉_eq_HLL₂₁₂ (R R' S S' : B) : cyclicShiftThetaHLSeg₉₉ R R' S S' = cyclicShiftThetaHLL₂₁₂ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₉₉ cyclicShiftThetaHLL₂₁₂
  rw [thetaHLSeg₈₄_eq_HLL₂₁₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₂ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R) R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₁₂₁ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₃ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₈₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₉₉` cut into segments. -/
def cyclicShiftThetaHLL₂₁₃ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₂₂ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (cyclicShiftThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₁₂_eq_HLL₂₁₃ (R R' S S' : B) : cyclicShiftThetaHLL₂₁₂ R R' S S' = cyclicShiftThetaHLL₂₁₃ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₁₂ cyclicShiftThetaHLL₂₁₃ cyclicShiftThetaHLL₂₁₁ cyclicShiftThetaHLSeg₁₂₂ cyclicShiftThetaHLSeg₁₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₉₉_eq_HLL₂₁₃_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₉₉ R R' S S' = cyclicShiftThetaHLL₂₁₃ R R' S S' := by
  rw [thetaHLSeg₉₉_eq_HLL₂₁₂, thetaHLL₂₁₂_eq_HLL₂₁₃]

/-- `HLSeg₁₀₁` with `HLSeg₉₉` cut into segments. -/
def cyclicShiftThetaHLL₂₁₄ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₂₁₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₀₁_eq_HLL₂₁₄ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₀₁ R R' S S' = cyclicShiftThetaHLL₂₁₄ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₀₁ cyclicShiftThetaHLL₂₁₄
  rw [thetaHLSeg₉₉_eq_HLL₂₁₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₄ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₁₂₂ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₀₁` cut into segments. -/
def cyclicShiftThetaHLL₂₁₅ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₂₄ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (cyclicShiftThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₁₄_eq_HLL₂₁₅ (R R' S S' : B) : cyclicShiftThetaHLL₂₁₄ R R' S S' = cyclicShiftThetaHLL₂₁₅ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₁₄ cyclicShiftThetaHLL₂₁₅ cyclicShiftThetaHLL₂₁₃ cyclicShiftThetaHLSeg₁₂₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₀₁_eq_HLL₂₁₅_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₀₁ R R' S S' = cyclicShiftThetaHLL₂₁₅ R R' S S' := by
  rw [thetaHLSeg₁₀₁_eq_HLL₂₁₄, thetaHLL₂₁₄_eq_HLL₂₁₅]

/-- `HLSeg₁₀₂` with `HLSeg₁₀₁` cut into segments. -/
def cyclicShiftThetaHLL₂₁₆ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₂₁₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₀₂_eq_HLL₂₁₆ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₀₂ R R' S S' = cyclicShiftThetaHLL₂₁₆ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₀₂ cyclicShiftThetaHLL₂₁₆
  rw [thetaHLSeg₁₀₁_eq_HLL₂₁₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₅ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₁₂₄ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₀₂` cut into segments. -/
def cyclicShiftThetaHLL₂₁₇ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (cyclicShiftThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₁₆_eq_HLL₂₁₇ (R R' S S' : B) : cyclicShiftThetaHLL₂₁₆ R R' S S' = cyclicShiftThetaHLL₂₁₇ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₁₆ cyclicShiftThetaHLL₂₁₇ cyclicShiftThetaHLL₂₁₅ cyclicShiftThetaHLSeg₁₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₀₂_eq_HLL₂₁₇_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₀₂ R R' S S' = cyclicShiftThetaHLL₂₁₇ R R' S S' := by
  rw [thetaHLSeg₁₀₂_eq_HLL₂₁₆, thetaHLL₂₁₆_eq_HLL₂₁₇]

/-- `HLF₇₉` with `HLSeg₁₀₂` cut into segments. -/
def cyclicShiftThetaHLL₂₁₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₁₇ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₃₉Y R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (Iso.refl (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R'))) ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₇₉_eq_HLL₂₁₈ (R R' S S' : B) : cyclicShiftThetaHLF₇₉ R R' S S' = cyclicShiftThetaHLL₂₁₈ R R' S S' := by
  unfold cyclicShiftThetaHLF₇₉ cyclicShiftThetaHLL₂₁₈
  rw [thetaHLSeg₁₀₂_eq_HLL₂₁₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₆ (R R' S S' : B) :
    assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≅
      (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R') (((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm ≪≫ whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R))).symm) ≪⊗≫
    whiskerRightIso ((pentagonator S S' R R').symm) ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- `HLPair₃₉Y` cut into segments. -/
def cyclicShiftThetaHLL₂₁₉ (R R' S S' : B) :
    assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≅
      (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (cyclicShiftThetaHLSeg₁₁₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₂₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPair₃₉Y_eq_HLL₂₁₉ (R R' S S' : B) : cyclicShiftThetaHLPair₃₉Y R R' S S' = cyclicShiftThetaHLL₂₁₉ R R' S S' := by
  unfold cyclicShiftThetaHLPair₃₉Y cyclicShiftThetaHLL₂₁₉ cyclicShiftThetaHLPair₃₇Y cyclicShiftThetaHLSeg₁₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPair₃₉Y_eq_HLL₂₁₉_cut (R R' S S' : B) : cyclicShiftThetaHLPair₃₉Y R R' S S' = cyclicShiftThetaHLL₂₁₉ R R' S S' := by
  rw [thetaHLPair₃₉Y_eq_HLL₂₁₉]

/-- `HLF₇₉` with `HLPair₃₉Y` cut into segments. -/
def cyclicShiftThetaHLL₂₂₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₁₇ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₁₉ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (Iso.refl (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R'))) ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLL₂₁₈_eq_HLL₂₂₀ (R R' S S' : B) : cyclicShiftThetaHLL₂₁₈ R R' S S' = cyclicShiftThetaHLL₂₂₀ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₁₈ cyclicShiftThetaHLL₂₂₀
  rw [thetaHLPair₃₉Y_eq_HLL₂₁₉_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHLPair₄₀Y (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₂₃ R R' S S' ≪⊗≫
    cyclicShiftThetaHLSeg₁₁₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₄₀ (R R' S S' : B) := whiskerRightIso (tensorIdLeft S S' (braid R R')) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLPair₄₀Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₄₀x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLPair₄₀Y R R' S S') ≪≫ whiskerRightIso (tensorIdLeft S S' (braid R R')) _

theorem thetaHLPair₄₀_eq (R R' S S' : B) : cyclicShiftThetaHLPair₄₀ R R' S S' = cyclicShiftThetaHLPair₄₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FN#2 and SL-R, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₈₀g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPair₄₀ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₂₀_eq_HLF₈₀g (R R' S S' : B) : cyclicShiftThetaHLL₂₂₀ R R' S S' = cyclicShiftThetaHLF₈₀g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₂₀ cyclicShiftThetaHLF₈₀g cyclicShiftThetaHLL₂₁₇ cyclicShiftThetaHLL₂₁₉ cyclicShiftThetaHLPair₄₀ cyclicShiftThetaHLPair₄₀Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 16. -/
def cyclicShiftThetaHLF₈₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPair₄₀x R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₀g_eq_HLF₈₀ (R R' S S' : B) : cyclicShiftThetaHLF₈₀g R R' S S' = cyclicShiftThetaHLF₈₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₀g cyclicShiftThetaHLF₈₀
  rw [thetaHLPair₄₀_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₇ (R R' S S' : B) :
    assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≅
      (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R') (assocNat (𝟙 S) (𝟙 S') (braid R R')) ≪⊗≫
    whiskerRightIso ((pentagonator S S' R R').symm) ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₆` cut into segments. -/
def cyclicShiftThetaHLL₂₂₁ (R R' S S' : B) :
    assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≅
      (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R') (whiskerRightIso ((tensorIdLeft S S' (braid R R')).symm) (assoc S S' (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₁₂₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₂₆_eq_HLL₂₂₁ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₆ R R' S S' = cyclicShiftThetaHLL₂₂₁ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₂₆ cyclicShiftThetaHLL₂₂₁ cyclicShiftThetaHLSeg₁₂₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₂₆_eq_HLL₂₂₁_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₆ R R' S S' = cyclicShiftThetaHLL₂₂₁ R R' S S' := by
  rw [thetaHLSeg₁₂₆_eq_HLL₂₂₁]

/-- `HLF₈₀` with `HLSeg₁₂₆` cut into segments. -/
def cyclicShiftThetaHLL₂₂₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPair₄₀x R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₂₁ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₀_eq_HLL₂₂₂ (R R' S S' : B) : cyclicShiftThetaHLF₈₀ R R' S S' = cyclicShiftThetaHLL₂₂₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₀ cyclicShiftThetaHLL₂₂₂
  rw [thetaHLSeg₁₂₆_eq_HLL₂₂₁_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₃₅ (R R' S S' : B) := (tensorIdLeft S S' (braid R R')) ≪≫ ((tensorIdLeft S S' (braid R R')).symm)

theorem thetaHLPairC₃₅_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₃₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₈₁g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLPair₄₀Y R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPairC₃₅ R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₂₂_eq_HLF₈₁g (R R' S S' : B) : cyclicShiftThetaHLL₂₂₂ R R' S S' = cyclicShiftThetaHLF₈₁g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₂₂ cyclicShiftThetaHLF₈₁g cyclicShiftThetaHLPair₄₀x cyclicShiftThetaHLL₂₂₁ cyclicShiftThetaHLPairC₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 16. -/
def cyclicShiftThetaHLF₈₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLPair₄₀Y R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₁g_eq_HLF₈₁ (R R' S S' : B) : cyclicShiftThetaHLF₈₁g R R' S S' = cyclicShiftThetaHLF₈₁ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₁g cyclicShiftThetaHLF₈₁
  rw [thetaHLPairC₃₅_eq]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₄₁ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLSeg₁₂₃ R R' S S') ≪≫ whiskerRightIso (assocUnit S S' (R' ⊗ R)) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₄₁x (R R' S S' : B) := whiskerRightIso (assocUnit S S' (R' ⊗ R)) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLSeg₁₂₃ R R' S S')

theorem thetaHLPair₄₁_eq (R R' S S' : B) : cyclicShiftThetaHLPair₄₁ R R' S S' = cyclicShiftThetaHLPair₄₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FN#2 and SL-R, reduction step 17 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₈₂g (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLPair₄₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R)) ((pentRev S S' R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPair₄₀Y_eq_HLF₈₂g (R R' S S' : B) : cyclicShiftThetaHLPair₄₀Y R R' S S' = cyclicShiftThetaHLF₈₂g R R' S S' := by
  unfold cyclicShiftThetaHLPair₄₀Y cyclicShiftThetaHLF₈₂g cyclicShiftThetaHLSeg₁₁₂ cyclicShiftThetaHLPair₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 17. -/
def cyclicShiftThetaHLF₈₂ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLPair₄₁x R R' S S' ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R)) ((pentRev S S' R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₂g_eq_HLF₈₂ (R R' S S' : B) : cyclicShiftThetaHLF₈₂g R R' S S' = cyclicShiftThetaHLF₈₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₂g cyclicShiftThetaHLF₈₂
  rw [thetaHLPair₄₁_eq]

theorem thetaHLPair₄₀Y_eq_HLF₈₂_d (R R' S S' : B) : cyclicShiftThetaHLPair₄₀Y R R' S S' = cyclicShiftThetaHLF₈₂ R R' S S' := by
  rw [thetaHLPair₄₀Y_eq_HLF₈₂g, thetaHLF₈₂g_eq_HLF₈₂]

/-- `HLF₈₁` with `HLPair₄₀Y` replaced by `HLF₈₂`. -/
def cyclicShiftThetaHLD₁₃₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLF₈₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₁_eq_HLD₁₃₄ (R R' S S' : B) : cyclicShiftThetaHLF₈₁ R R' S S' = cyclicShiftThetaHLD₁₃₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₁ cyclicShiftThetaHLD₁₃₄
  rw [thetaHLPair₄₀Y_eq_HLF₈₂_d]

/-- After FN#2 and SL-R, reduction step 18 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₈₃g (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R)) (cyclicShiftThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R)) ((pentRev S S' R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₈₂_eq_HLF₈₃g (R R' S S' : B) : cyclicShiftThetaHLF₈₂ R R' S S' = cyclicShiftThetaHLF₈₃g R R' S S' := by
  unfold cyclicShiftThetaHLF₈₂ cyclicShiftThetaHLF₈₃g cyclicShiftThetaHLPair₄₁x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 18. -/
def cyclicShiftThetaHLF₈₃ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assoc S S' (R' ⊗ R)) ≪≫ (ρ_ (assoc S S' (R' ⊗ R))).symm ≪≫ whiskerLeftIso (assoc S S' (R' ⊗ R)) ((assocCounit S S' (R' ⊗ R)).symm) ≪≫ (α_ (assoc S S' (R' ⊗ R)) (assocInv S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R)) (cyclicShiftThetaHLSeg₁₂₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R)) ((pentRev S S' R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₃g_eq_HLF₈₃ (R R' S S' : B) : cyclicShiftThetaHLF₈₃g R R' S S' = cyclicShiftThetaHLF₈₃ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₃g cyclicShiftThetaHLF₈₃
  rw [show whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R)) = λ_ (assoc S S' (R' ⊗ R)) ≪≫ (ρ_ (assoc S S' (R' ⊗ R))).symm ≪≫ whiskerLeftIso (assoc S S' (R' ⊗ R)) ((assocCounit S S' (R' ⊗ R)).symm) ≪≫ (α_ (assoc S S' (R' ⊗ R)) (assocInv S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit S S' (R' ⊗ R)) (assocCounit S S' (R' ⊗ R)) (assocUnit_assocCounit_left S S' (R' ⊗ R))]

theorem thetaHLF₈₂_eq_HLF₈₃_d (R R' S S' : B) : cyclicShiftThetaHLF₈₂ R R' S S' = cyclicShiftThetaHLF₈₃ R R' S S' := by
  rw [thetaHLF₈₂_eq_HLF₈₃g, thetaHLF₈₃g_eq_HLF₈₃]

/-- `HLD₁₃₄` with `HLF₈₂` replaced by `HLF₈₃`. -/
def cyclicShiftThetaHLD₁₃₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₅ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLF₈₃ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₃₄_eq_HLD₁₃₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₃₄ R R' S S' = cyclicShiftThetaHLD₁₃₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₃₄ cyclicShiftThetaHLD₁₃₅
  rw [thetaHLF₈₂_eq_HLF₈₃_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₈ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R) R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R')) (pentagonator S S' R R') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₂` cut into segments. -/
def cyclicShiftThetaHLL₂₂₃ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₂₈ R R' S S') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₂₂_eq_HLL₂₂₃ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₂ R R' S S' = cyclicShiftThetaHLL₂₂₃ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₂₂ cyclicShiftThetaHLL₂₂₃ cyclicShiftThetaHLSeg₁₂₁ cyclicShiftThetaHLSeg₁₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₂₂_eq_HLL₂₂₃_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₂ R R' S S' = cyclicShiftThetaHLL₂₂₃ R R' S S' := by
  rw [thetaHLSeg₁₂₂_eq_HLL₂₂₃]

/-- `HLSeg₁₂₄` with `HLSeg₁₂₂` cut into segments. -/
def cyclicShiftThetaHLL₂₂₄ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₂₂₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₂₄_eq_HLL₂₂₄ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₄ R R' S S' = cyclicShiftThetaHLL₂₂₄ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₂₄ cyclicShiftThetaHLL₂₂₄
  rw [thetaHLSeg₁₂₂_eq_HLL₂₂₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₂₉ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₁₂₈ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₄` cut into segments. -/
def cyclicShiftThetaHLL₂₂₅ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₂₉ R R' S S') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₂₄_eq_HLL₂₂₅ (R R' S S' : B) : cyclicShiftThetaHLL₂₂₄ R R' S S' = cyclicShiftThetaHLL₂₂₅ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₂₄ cyclicShiftThetaHLL₂₂₅ cyclicShiftThetaHLL₂₂₃ cyclicShiftThetaHLSeg₁₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₂₄_eq_HLL₂₂₅_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₄ R R' S S' = cyclicShiftThetaHLL₂₂₅ R R' S S' := by
  rw [thetaHLSeg₁₂₄_eq_HLL₂₂₄, thetaHLL₂₂₄_eq_HLL₂₂₅]

/-- `HLSeg₁₂₅` with `HLSeg₁₂₄` cut into segments. -/
def cyclicShiftThetaHLL₂₂₆ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₂₂₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₂₅_eq_HLL₂₂₆ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₅ R R' S S' = cyclicShiftThetaHLL₂₂₆ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₂₅ cyclicShiftThetaHLL₂₂₆
  rw [thetaHLSeg₁₂₄_eq_HLL₂₂₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₃₀ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₁₂₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₂₅` cut into segments. -/
def cyclicShiftThetaHLL₂₂₇ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₀ R R' S S') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₂₆_eq_HLL₂₂₇ (R R' S S' : B) : cyclicShiftThetaHLL₂₂₆ R R' S S' = cyclicShiftThetaHLL₂₂₇ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₂₆ cyclicShiftThetaHLL₂₂₇ cyclicShiftThetaHLL₂₂₅ cyclicShiftThetaHLSeg₁₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₂₅_eq_HLL₂₂₇_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₅ R R' S S' = cyclicShiftThetaHLL₂₂₇ R R' S S' := by
  rw [thetaHLSeg₁₂₅_eq_HLL₂₂₆, thetaHLL₂₂₆_eq_HLL₂₂₇]

/-- `HLD₁₃₅` with `HLSeg₁₂₅` cut into segments. -/
def cyclicShiftThetaHLL₂₂₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLF₈₃ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₃₅_eq_HLL₂₂₈ (R R' S S' : B) : cyclicShiftThetaHLD₁₃₅ R R' S S' = cyclicShiftThetaHLL₂₂₈ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₃₅ cyclicShiftThetaHLL₂₂₈
  rw [thetaHLSeg₁₂₅_eq_HLL₂₂₇_cut]

/-- `HLSeg₁₂₃` cut into segments. -/
def cyclicShiftThetaHLL₂₂₉ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₂₃_eq_HLL₂₂₉ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₃ R R' S S' = cyclicShiftThetaHLL₂₂₉ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₂₃ cyclicShiftThetaHLL₂₂₉ cyclicShiftThetaHLSeg₈₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₂₃_eq_HLL₂₂₉_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₂₃ R R' S S' = cyclicShiftThetaHLL₂₂₉ R R' S S' := by
  rw [thetaHLSeg₁₂₃_eq_HLL₂₂₉]

/-- `HLF₈₃` with `HLSeg₁₂₃` cut into segments. -/
def cyclicShiftThetaHLL₂₃₀ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assoc S S' (R' ⊗ R)) ≪≫ (ρ_ (assoc S S' (R' ⊗ R))).symm ≪≫ whiskerLeftIso (assoc S S' (R' ⊗ R)) ((assocCounit S S' (R' ⊗ R)).symm) ≪≫ (α_ (assoc S S' (R' ⊗ R)) (assocInv S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R)) (cyclicShiftThetaHLL₂₂₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R)) ((pentRev S S' R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₃_eq_HLL₂₃₀ (R R' S S' : B) : cyclicShiftThetaHLF₈₃ R R' S S' = cyclicShiftThetaHLL₂₃₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₃ cyclicShiftThetaHLL₂₃₀
  rw [thetaHLSeg₁₂₃_eq_HLL₂₂₉_cut]

/-- `HLF₈₃` cut into segments. -/
def cyclicShiftThetaHLL₂₃₁ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ (assoc S S' (R' ⊗ R)) ≪≫ (ρ_ (assoc S S' (R' ⊗ R))).symm ≪≫ whiskerLeftIso (assoc S S' (R' ⊗ R)) ((assocCounit S S' (R' ⊗ R)).symm) ≪≫ (α_ (assoc S S' (R' ⊗ R)) (assocInv S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R)) (whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R)) (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit S' R' R)).symm) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator S S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso ((assocUnit S S' (R' ⊗ R)).symm) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₃₀_eq_HLL₂₃₁ (R R' S S' : B) : cyclicShiftThetaHLL₂₃₀ R R' S S' = cyclicShiftThetaHLL₂₃₁ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₃₀ cyclicShiftThetaHLL₂₃₁ cyclicShiftThetaHLL₂₂₉ pentRev fullMate compCounit₂ compUnit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLF₈₃_eq_HLL₂₃₁_cut (R R' S S' : B) : cyclicShiftThetaHLF₈₃ R R' S S' = cyclicShiftThetaHLL₂₃₁ R R' S S' := by
  rw [thetaHLF₈₃_eq_HLL₂₃₀, thetaHLL₂₃₀_eq_HLL₂₃₁]

/-- `HLD₁₃₅` with `HLF₈₃` cut into segments. -/
def cyclicShiftThetaHLL₂₃₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₂₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLL₂₃₁ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLL₂₂₈_eq_HLL₂₃₂ (R R' S S' : B) : cyclicShiftThetaHLL₂₂₈ R R' S S' = cyclicShiftThetaHLL₂₃₂ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₂₈ cyclicShiftThetaHLL₂₃₂
  rw [thetaHLF₈₃_eq_HLL₂₃₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHLPair₄₂Y (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit S S' (R' ⊗ R)).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R)) (whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit S' R' R)).symm) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (pentagonator S S' R' R) (assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso ((assocUnit S S' (R' ⊗ R)).symm) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₄₂ (R R' S S' : B) := whiskerRightIso ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLPair₄₂Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₄₂x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLPair₄₂Y R R' S S') ≪≫ whiskerRightIso ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) _

theorem thetaHLPair₄₂_eq (R R' S S' : B) : cyclicShiftThetaHLPair₄₂ R R' S S' = cyclicShiftThetaHLPair₄₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FN#2 and SL-R, reduction step 18 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₈₄g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₃₀ R R' S S') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPair₄₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₃₂_eq_HLF₈₄g (R R' S S' : B) : cyclicShiftThetaHLL₂₃₂ R R' S S' = cyclicShiftThetaHLF₈₄g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₃₂ cyclicShiftThetaHLF₈₄g cyclicShiftThetaHLL₂₂₇ cyclicShiftThetaHLL₂₃₁ cyclicShiftThetaHLPair₄₂ cyclicShiftThetaHLPair₄₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 18. -/
def cyclicShiftThetaHLF₈₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₃₀ R R' S S') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPair₄₂x R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₇ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₈₄g_eq_HLF₈₄ (R R' S S' : B) : cyclicShiftThetaHLF₈₄g R R' S S' = cyclicShiftThetaHLF₈₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₈₄g cyclicShiftThetaHLF₈₄
  rw [thetaHLPair₄₂_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₃₆ (R R' S S' : B) := ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪≫ (assocNat (𝟙 S) (𝟙 S') (braid R R'))

theorem thetaHLPairC₃₆_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₃₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After FN#2 and SL-R, reduction step 18 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₈₅g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₃₀ R R' S S') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLPair₄₂Y R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftThetaHLPairC₃₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S S' R R').symm) ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₂₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
