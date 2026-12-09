import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27e

/-!
# Region 6f, Θ-half, Stage 3, part 27 — the head against r3–r6: `thetaHead_eq_reduce₀` — part 6 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H5–H8). `cyclicShiftThetaHeadE₁` (Region6fT26p: the head behind r1, r2 followed by Ω, in elementary cells) is compared with the steps r3–r6 of the canonical reduction: the chain `cyclicShiftThetaHL₀ = HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` on `Word₀₂` is reduced to the identity. Bricks: **KYB′#2** `braid_kill_through_yangBaxter_second_eq_tensorRight R S S' R'` (the head's Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'` with the kill of `ν_{S',S}` becomes r3's `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` with the kill in the slot `(− ⊗ R) ⊗ R'`; H5), **SL-R** `whiskerRightEquivCounit_nested_eq (syllepsis S' S) R R'` (that kill is the block kill in the slot `− ⊗ (R ⊗ R')`), **FN#2** `braid_kill_through_interchange_left_eq S' S R R'` (the head's far move `(braidInterchange S R S' R')⁻¹` with the block kill becomes r4's `braidInterchange S' R S R'` with the block kill in the slot `− ⊗ (R' ⊗ R)`; H7), **SL-R** at `(R', R)` on the inverse of r5's kill. Everything else — H6 (the far move past r3's Yang–Baxter) and H8 (Ω and the frames against r6: the pentagonators `R S' S R'`, `S' R S R'`, `S' S R R'`, and against r5, r4, r3: `S S' R' R`, `S S' R R'`, `S R S' R'`) — is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer. `cyclicShiftReduce₀Step6` ends at the def `cyclicShiftMinWord`; its copy `cyclicShiftThetaStep6E` has the seven letters in its type (`reduce₀Step6_eq_E`, by `rfl`). Result: **`thetaHead_eq_reduce₀`**. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h7.py`).

This module:
* reduction step 14: cancel (pentagonator S' S R R').symm with step 28 (right, 1 runs)
* reduction step 15: cancel assocNat (𝟙 S') (𝟙 S) (braid R R') with step 27 (right, 1 runs)
* reduction step 16: cancel assocUnit S' S (R' ⊗ R) with step 27 (right, 1 runs)
* reduction step 17: cancel (tensorIdLeft S' S (braid R R')).symm with step 25 (right, 1 runs)

Continued in Region6fT27g.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₄₅_eq_HLL₈₇ (R R' S S' : B) : cyclicShiftThetaHLSeg₄₅ R R' S S' = cyclicShiftThetaHLL₈₇ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₄₅ cyclicShiftThetaHLL₈₇ cyclicShiftThetaHLSeg₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₄₅_eq_HLL₈₇_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₄₅ R R' S S' = cyclicShiftThetaHLL₈₇ R R' S S' := by
  rw [thetaHLSeg₄₅_eq_HLL₈₇]

/-- `HLSeg₅₀` with `HLSeg₄₅` cut into segments. -/
def cyclicShiftThetaHLL₈₈ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLL₈₇ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₅₀_eq_HLL₈₈ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₀ R R' S S' = cyclicShiftThetaHLL₈₈ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₀ cyclicShiftThetaHLL₈₈
  rw [thetaHLSeg₄₅_eq_HLL₈₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₃ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLSeg₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₀` cut into segments. -/
def cyclicShiftThetaHLL₈₉ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' S R R') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₅₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₈₈_eq_HLL₈₉ (R R' S S' : B) : cyclicShiftThetaHLL₈₈ R R' S S' = cyclicShiftThetaHLL₈₉ R R' S S' := by
  unfold cyclicShiftThetaHLL₈₈ cyclicShiftThetaHLL₈₉ cyclicShiftThetaHLL₈₇ cyclicShiftThetaHLSeg₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₀_eq_HLL₈₉_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₀ R R' S S' = cyclicShiftThetaHLL₈₉ R R' S S' := by
  rw [thetaHLSeg₅₀_eq_HLL₈₈, thetaHLL₈₈_eq_HLL₈₉]

/-- `HLSeg₅₁` with `HLSeg₅₀` cut into segments. -/
def cyclicShiftThetaHLL₉₀ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLL₈₉ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₅₁_eq_HLL₉₀ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₁ R R' S S' = cyclicShiftThetaHLL₉₀ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₁ cyclicShiftThetaHLL₉₀
  rw [thetaHLSeg₅₀_eq_HLL₈₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₄ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLSeg₅₃ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₁` cut into segments. -/
def cyclicShiftThetaHLL₉₁ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' S R R') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₅₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₉₀_eq_HLL₉₁ (R R' S S' : B) : cyclicShiftThetaHLL₉₀ R R' S S' = cyclicShiftThetaHLL₉₁ R R' S S' := by
  unfold cyclicShiftThetaHLL₉₀ cyclicShiftThetaHLL₉₁ cyclicShiftThetaHLL₈₉ cyclicShiftThetaHLSeg₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₁_eq_HLL₉₁_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₁ R R' S S' = cyclicShiftThetaHLL₉₁ R R' S S' := by
  rw [thetaHLSeg₅₁_eq_HLL₉₀, thetaHLL₉₀_eq_HLL₉₁]

/-- `HLF₂₉` with `HLSeg₅₁` cut into segments. -/
def cyclicShiftThetaHLL₉₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₄₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₅x R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₉₁ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₂₉_eq_HLL₉₂ (R R' S S' : B) : cyclicShiftThetaHLF₂₉ R R' S S' = cyclicShiftThetaHLL₉₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₂₉ cyclicShiftThetaHLL₉₂
  rw [thetaHLSeg₅₁_eq_HLL₉₁_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₁₃ (R R' S S' : B) := ((pentagonator S' S R R').symm) ≪≫ (pentagonator S' S R R')

theorem thetaHLPairC₁₃_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₁₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After KYB′#2 and SL-R, reduction step 14 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₃₀g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₄₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPairC₁₃ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₉₂_eq_HLF₃₀g (R R' S S' : B) : cyclicShiftThetaHLL₉₂ R R' S S' = cyclicShiftThetaHLF₃₀g R R' S S' := by
  unfold cyclicShiftThetaHLL₉₂ cyclicShiftThetaHLF₃₀g cyclicShiftThetaHLPair₁₅x cyclicShiftThetaHLL₉₁ cyclicShiftThetaHLPairC₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 14. -/
def cyclicShiftThetaHLF₃₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₄₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R'))) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₀g_eq_HLF₃₀ (R R' S S' : B) : cyclicShiftThetaHLF₃₀g R R' S S' = cyclicShiftThetaHLF₃₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₀g cyclicShiftThetaHLF₃₀
  rw [thetaHLPairC₁₃_eq]

theorem thetaHLF₂₉_eq_HLF₃₀_d (R R' S S' : B) : cyclicShiftThetaHLF₂₉ R R' S S' = cyclicShiftThetaHLF₃₀ R R' S S' := by
  rw [thetaHLF₂₉_eq_HLL₉₂, thetaHLL₉₂_eq_HLF₃₀g, thetaHLF₃₀g_eq_HLF₃₀]

/-- `HLD₇₁` with `HLF₂₉` replaced by `HLF₃₀`. -/
def cyclicShiftThetaHLD₇₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₃₀ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₁_eq_HLD₇₃ (R R' S S' : B) : cyclicShiftThetaHLD₇₁ R R' S S' = cyclicShiftThetaHLD₇₃ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₁ cyclicShiftThetaHLD₇₃
  rw [thetaHLF₂₉_eq_HLF₃₀_d]

/-- `HLD₇₂` with `HLD₇₁` replaced by `HLD₇₃`. -/
def cyclicShiftThetaHLD₇₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₇₃ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₂_eq_HLD₇₄ (R R' S S' : B) : cyclicShiftThetaHLD₇₂ R R' S S' = cyclicShiftThetaHLD₇₄ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₂ cyclicShiftThetaHLD₇₄
  rw [thetaHLD₇₁_eq_HLD₇₃]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₅ (R R' S S' : B) :
    (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerRightIso ((tensorIdLeft S' S (braid R R')).symm) (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₄₉` cut into segments. -/
def cyclicShiftThetaHLL₉₃ (R R' S S' : B) :
    (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₅₅ R R' S S' ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S') (𝟙 S) (braid R R')) (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₄₉_eq_HLL₉₃ (R R' S S' : B) : cyclicShiftThetaHLSeg₄₉ R R' S S' = cyclicShiftThetaHLL₉₃ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₄₉ cyclicShiftThetaHLL₉₃ cyclicShiftThetaHLSeg₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₄₉_eq_HLL₉₃_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₄₉ R R' S S' = cyclicShiftThetaHLL₉₃ R R' S S' := by
  rw [thetaHLSeg₄₉_eq_HLL₉₃]

/-- `HLF₃₀` with `HLSeg₄₉` cut into segments. -/
def cyclicShiftThetaHLL₉₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLL₉₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R'))) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₀_eq_HLL₉₄ (R R' S S' : B) : cyclicShiftThetaHLF₃₀ R R' S S' = cyclicShiftThetaHLL₉₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₀ cyclicShiftThetaHLL₉₄
  rw [thetaHLSeg₄₉_eq_HLL₉₃_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₁₆ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (assocNat (𝟙 S') (𝟙 S) (braid R R'))) ≪≫ whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₁₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (assocNat (𝟙 S') (𝟙 S) (braid R R')))

theorem thetaHLPair₁₆_eq (R R' S S' : B) : cyclicShiftThetaHLPair₁₆ R R' S S' = cyclicShiftThetaHLPair₁₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2 and SL-R, reduction step 15 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₃₁g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₆ R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₉₄_eq_HLF₃₁g (R R' S S' : B) : cyclicShiftThetaHLL₉₄ R R' S S' = cyclicShiftThetaHLF₃₁g R R' S S' := by
  unfold cyclicShiftThetaHLL₉₄ cyclicShiftThetaHLF₃₁g cyclicShiftThetaHLL₉₃ cyclicShiftThetaHLPair₁₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 15. -/
def cyclicShiftThetaHLF₃₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₆x R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₁g_eq_HLF₃₁ (R R' S S' : B) : cyclicShiftThetaHLF₃₁g R R' S S' = cyclicShiftThetaHLF₃₁ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₁g cyclicShiftThetaHLF₃₁
  rw [thetaHLPair₁₆_eq]

theorem thetaHLF₃₀_eq_HLF₃₁_d (R R' S S' : B) : cyclicShiftThetaHLF₃₀ R R' S S' = cyclicShiftThetaHLF₃₁ R R' S S' := by
  rw [thetaHLF₃₀_eq_HLL₉₄, thetaHLL₉₄_eq_HLF₃₁g, thetaHLF₃₁g_eq_HLF₃₁]

/-- `HLD₇₃` with `HLF₃₀` replaced by `HLF₃₁`. -/
def cyclicShiftThetaHLD₇₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₃_eq_HLD₇₅ (R R' S S' : B) : cyclicShiftThetaHLD₇₃ R R' S S' = cyclicShiftThetaHLD₇₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₃ cyclicShiftThetaHLD₇₅
  rw [thetaHLF₃₀_eq_HLF₃₁_d]

/-- `HLD₇₄` with `HLD₇₃` replaced by `HLD₇₅`. -/
def cyclicShiftThetaHLD₇₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₇₅ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₄_eq_HLD₇₆ (R R' S S' : B) : cyclicShiftThetaHLD₇₄ R R' S S' = cyclicShiftThetaHLD₇₆ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₄ cyclicShiftThetaHLD₇₆
  rw [thetaHLD₇₃_eq_HLD₇₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₆ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (tensorIdLeft S' S (braid R R')) (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ((assocUnit S' S (R' ⊗ R)).symm) ≪⊗≫
    whiskerRightIso (pentVar₂ S' R S R') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit S' (S ⊗ R) R').symm) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₂` cut into segments. -/
def cyclicShiftThetaHLL₉₅ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((assocNat (𝟙 S') (𝟙 S) (braid R R')).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₅₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₅₂_eq_HLL₉₅ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₂ R R' S S' = cyclicShiftThetaHLL₉₅ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₂ cyclicShiftThetaHLL₉₅ cyclicShiftThetaHLSeg₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₂_eq_HLL₉₅_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₂ R R' S S' = cyclicShiftThetaHLL₉₅ R R' S S' := by
  rw [thetaHLSeg₅₂_eq_HLL₉₅]

/-- `HLSeg₅₃` with `HLSeg₅₂` cut into segments. -/
def cyclicShiftThetaHLL₉₆ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLL₉₅ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₅₃_eq_HLL₉₆ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₃ R R' S S' = cyclicShiftThetaHLL₉₆ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₃ cyclicShiftThetaHLL₉₆
  rw [thetaHLSeg₅₂_eq_HLL₉₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₇ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLSeg₅₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₃` cut into segments. -/
def cyclicShiftThetaHLL₉₇ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((assocNat (𝟙 S') (𝟙 S) (braid R R')).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₉₆_eq_HLL₉₇ (R R' S S' : B) : cyclicShiftThetaHLL₉₆ R R' S S' = cyclicShiftThetaHLL₉₇ R R' S S' := by
  unfold cyclicShiftThetaHLL₉₆ cyclicShiftThetaHLL₉₇ cyclicShiftThetaHLL₉₅ cyclicShiftThetaHLSeg₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₃_eq_HLL₉₇_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₃ R R' S S' = cyclicShiftThetaHLL₉₇ R R' S S' := by
  rw [thetaHLSeg₅₃_eq_HLL₉₆, thetaHLL₉₆_eq_HLL₉₇]

/-- `HLSeg₅₄` with `HLSeg₅₃` cut into segments. -/
def cyclicShiftThetaHLL₉₈ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLL₉₇ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₅₄_eq_HLL₉₈ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₄ R R' S S' = cyclicShiftThetaHLL₉₈ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₄ cyclicShiftThetaHLL₉₈
  rw [thetaHLSeg₅₃_eq_HLL₉₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₈ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLSeg₅₇ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₄` cut into segments. -/
def cyclicShiftThetaHLL₉₉ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((assocNat (𝟙 S') (𝟙 S) (braid R R')).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₅₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₉₈_eq_HLL₉₉ (R R' S S' : B) : cyclicShiftThetaHLL₉₈ R R' S S' = cyclicShiftThetaHLL₉₉ R R' S S' := by
  unfold cyclicShiftThetaHLL₉₈ cyclicShiftThetaHLL₉₉ cyclicShiftThetaHLL₉₇ cyclicShiftThetaHLSeg₅₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₄_eq_HLL₉₉_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₄ R R' S S' = cyclicShiftThetaHLL₉₉ R R' S S' := by
  rw [thetaHLSeg₅₄_eq_HLL₉₈, thetaHLL₉₈_eq_HLL₉₉]

/-- `HLF₃₁` with `HLSeg₅₄` cut into segments. -/
def cyclicShiftThetaHLL₁₀₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₆x R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₉₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₁_eq_HLL₁₀₀ (R R' S S' : B) : cyclicShiftThetaHLF₃₁ R R' S S' = cyclicShiftThetaHLL₁₀₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₁ cyclicShiftThetaHLL₁₀₀
  rw [thetaHLSeg₅₄_eq_HLL₉₉_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₁₄ (R R' S S' : B) := (assocNat (𝟙 S') (𝟙 S) (braid R R')) ≪≫ ((assocNat (𝟙 S') (𝟙 S) (braid R R')).symm)

theorem thetaHLPairC₁₄_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₁₄ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2 and SL-R, reduction step 15 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₃₂g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftThetaHLPairC₁₄ R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₀₀_eq_HLF₃₂g (R R' S S' : B) : cyclicShiftThetaHLL₁₀₀ R R' S S' = cyclicShiftThetaHLF₃₂g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₀₀ cyclicShiftThetaHLF₃₂g cyclicShiftThetaHLPair₁₆x cyclicShiftThetaHLL₉₉ cyclicShiftThetaHLPairC₁₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 15. -/
def cyclicShiftThetaHLF₃₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (Iso.refl (((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₅₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₂g_eq_HLF₃₂ (R R' S S' : B) : cyclicShiftThetaHLF₃₂g R R' S S' = cyclicShiftThetaHLF₃₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₂g cyclicShiftThetaHLF₃₂
  rw [thetaHLPairC₁₄_eq]

theorem thetaHLF₃₁_eq_HLF₃₂_d (R R' S S' : B) : cyclicShiftThetaHLF₃₁ R R' S S' = cyclicShiftThetaHLF₃₂ R R' S S' := by
  rw [thetaHLF₃₁_eq_HLL₁₀₀, thetaHLL₁₀₀_eq_HLF₃₂g, thetaHLF₃₂g_eq_HLF₃₂]

/-- `HLD₇₅` with `HLF₃₁` replaced by `HLF₃₂`. -/
def cyclicShiftThetaHLD₇₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₃₂ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₅_eq_HLD₇₇ (R R' S S' : B) : cyclicShiftThetaHLD₇₅ R R' S S' = cyclicShiftThetaHLD₇₇ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₅ cyclicShiftThetaHLD₇₇
  rw [thetaHLF₃₁_eq_HLF₃₂_d]

/-- `HLD₇₆` with `HLD₇₅` replaced by `HLD₇₇`. -/
def cyclicShiftThetaHLD₇₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₇₇ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₆_eq_HLD₇₈ (R R' S S' : B) : cyclicShiftThetaHLD₇₆ R R' S S' = cyclicShiftThetaHLD₇₈ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₆ cyclicShiftThetaHLD₇₈
  rw [thetaHLD₇₅_eq_HLD₇₇]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₅₉ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ((assocUnit S' S (R' ⊗ R)).symm) ≪⊗≫
    whiskerRightIso (pentVar₂ S' R S R') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit S' (S ⊗ R) R').symm) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₆` cut into segments. -/
def cyclicShiftThetaHLL₁₀₁ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (tensorIdLeft S' S (braid R R')) (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₅₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₅₆_eq_HLL₁₀₁ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₆ R R' S S' = cyclicShiftThetaHLL₁₀₁ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₆ cyclicShiftThetaHLL₁₀₁ cyclicShiftThetaHLSeg₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₆_eq_HLL₁₀₁_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₆ R R' S S' = cyclicShiftThetaHLL₁₀₁ R R' S S' := by
  rw [thetaHLSeg₅₆_eq_HLL₁₀₁]

/-- `HLSeg₅₇` with `HLSeg₅₆` cut into segments. -/
def cyclicShiftThetaHLL₁₀₂ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLL₁₀₁ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₅₇_eq_HLL₁₀₂ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₇ R R' S S' = cyclicShiftThetaHLL₁₀₂ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₇ cyclicShiftThetaHLL₁₀₂
  rw [thetaHLSeg₅₆_eq_HLL₁₀₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₆₀ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLSeg₅₉ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₇` cut into segments. -/
def cyclicShiftThetaHLL₁₀₃ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (tensorIdLeft S' S (braid R R')) (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₆₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₀₂_eq_HLL₁₀₃ (R R' S S' : B) : cyclicShiftThetaHLL₁₀₂ R R' S S' = cyclicShiftThetaHLL₁₀₃ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₀₂ cyclicShiftThetaHLL₁₀₃ cyclicShiftThetaHLL₁₀₁ cyclicShiftThetaHLSeg₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₇_eq_HLL₁₀₃_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₇ R R' S S' = cyclicShiftThetaHLL₁₀₃ R R' S S' := by
  rw [thetaHLSeg₅₇_eq_HLL₁₀₂, thetaHLL₁₀₂_eq_HLL₁₀₃]

/-- `HLSeg₅₈` with `HLSeg₅₇` cut into segments. -/
def cyclicShiftThetaHLL₁₀₄ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLL₁₀₃ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₅₈_eq_HLL₁₀₄ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₈ R R' S S' = cyclicShiftThetaHLL₁₀₄ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₈ cyclicShiftThetaHLL₁₀₄
  rw [thetaHLSeg₅₇_eq_HLL₁₀₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₆₁ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLSeg₆₀ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₈` cut into segments. -/
def cyclicShiftThetaHLL₁₀₅ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (tensorIdLeft S' S (braid R R')) (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHLSeg₆₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₀₄_eq_HLL₁₀₅ (R R' S S' : B) : cyclicShiftThetaHLL₁₀₄ R R' S S' = cyclicShiftThetaHLL₁₀₅ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₀₄ cyclicShiftThetaHLL₁₀₅ cyclicShiftThetaHLL₁₀₃ cyclicShiftThetaHLSeg₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₈_eq_HLL₁₀₅_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₈ R R' S S' = cyclicShiftThetaHLL₁₀₅ R R' S S' := by
  rw [thetaHLSeg₅₈_eq_HLL₁₀₄, thetaHLL₁₀₄_eq_HLL₁₀₅]

/-- `HLF₃₂` with `HLSeg₅₈` cut into segments. -/
def cyclicShiftThetaHLL₁₀₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftThetaHLSeg₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (Iso.refl (((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₀₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₂_eq_HLL₁₀₆ (R R' S S' : B) : cyclicShiftThetaHLF₃₂ R R' S S' = cyclicShiftThetaHLL₁₀₆ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₂ cyclicShiftThetaHLL₁₀₆
  rw [thetaHLSeg₅₈_eq_HLL₁₀₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHLPair₁₇Y (R R' S S' : B) :
    ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ((tensorIdLeft S' S (braid R R')).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (tensorIdLeft S' S (braid R R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₁₇ (R R' S S' : B) := whiskerLeftIso _ (assocUnit S' S (R' ⊗ R)) ≪≫ whiskerRightIso (cyclicShiftThetaHLPair₁₇Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₁₇x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLPair₁₇Y R R' S S') _ ≪≫ whiskerLeftIso _ (assocUnit S' S (R' ⊗ R))

theorem thetaHLPair₁₇_eq (R R' S S' : B) : cyclicShiftThetaHLPair₁₇ R R' S S' = cyclicShiftThetaHLPair₁₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2 and SL-R, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₃₃g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLPair₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₆₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₀₆_eq_HLF₃₃g (R R' S S' : B) : cyclicShiftThetaHLL₁₀₆ R R' S S' = cyclicShiftThetaHLF₃₃g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₀₆ cyclicShiftThetaHLF₃₃g cyclicShiftThetaHLSeg₅₅ cyclicShiftThetaHLL₁₀₅ cyclicShiftThetaHLPair₁₇ cyclicShiftThetaHLPair₁₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 16. -/
def cyclicShiftThetaHLF₃₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLPair₁₇x R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₆₁ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₃g_eq_HLF₃₃ (R R' S S' : B) : cyclicShiftThetaHLF₃₃g R R' S S' = cyclicShiftThetaHLF₃₃ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₃g cyclicShiftThetaHLF₃₃
  rw [thetaHLPair₁₇_eq]

theorem thetaHLF₃₂_eq_HLF₃₃_d (R R' S S' : B) : cyclicShiftThetaHLF₃₂ R R' S S' = cyclicShiftThetaHLF₃₃ R R' S S' := by
  rw [thetaHLF₃₂_eq_HLL₁₀₆, thetaHLL₁₀₆_eq_HLF₃₃g, thetaHLF₃₃g_eq_HLF₃₃]

/-- `HLD₇₇` with `HLF₃₂` replaced by `HLF₃₃`. -/
def cyclicShiftThetaHLD₇₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₃₃ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₇_eq_HLD₇₉ (R R' S S' : B) : cyclicShiftThetaHLD₇₇ R R' S S' = cyclicShiftThetaHLD₇₉ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₇ cyclicShiftThetaHLD₇₉
  rw [thetaHLF₃₂_eq_HLF₃₃_d]

/-- `HLD₇₈` with `HLD₇₇` replaced by `HLD₇₉`. -/
def cyclicShiftThetaHLD₈₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₇₉ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₈_eq_HLD₈₀ (R R' S S' : B) : cyclicShiftThetaHLD₇₈ R R' S S' = cyclicShiftThetaHLD₈₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₈ cyclicShiftThetaHLD₈₀
  rw [thetaHLD₇₇_eq_HLD₇₉]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₆₂ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₂ S' R S R') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) (assocInv S' (S ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ((assocUnit S' (S ⊗ R) R').symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₅₉` cut into segments. -/
def cyclicShiftThetaHLL₁₀₇ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ((assocUnit S' S (R' ⊗ R)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₆₂ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₅₉_eq_HLL₁₀₇ (R R' S S' : B) : cyclicShiftThetaHLSeg₅₉ R R' S S' = cyclicShiftThetaHLL₁₀₇ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₅₉ cyclicShiftThetaHLL₁₀₇ cyclicShiftThetaHLSeg₆₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₅₉_eq_HLL₁₀₇_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₅₉ R R' S S' = cyclicShiftThetaHLL₁₀₇ R R' S S' := by
  rw [thetaHLSeg₅₉_eq_HLL₁₀₇]

/-- `HLSeg₆₀` with `HLSeg₅₉` cut into segments. -/
def cyclicShiftThetaHLL₁₀₈ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLL₁₀₇ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₆₀_eq_HLL₁₀₈ (R R' S S' : B) : cyclicShiftThetaHLSeg₆₀ R R' S S' = cyclicShiftThetaHLL₁₀₈ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₆₀ cyclicShiftThetaHLL₁₀₈
  rw [thetaHLSeg₅₉_eq_HLL₁₀₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₆₃ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHLSeg₆₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₆₀` cut into segments. -/
def cyclicShiftThetaHLL₁₀₉ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ((assocUnit S' S (R' ⊗ R)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₆₃ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₀₈_eq_HLL₁₀₉ (R R' S S' : B) : cyclicShiftThetaHLL₁₀₈ R R' S S' = cyclicShiftThetaHLL₁₀₉ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₀₈ cyclicShiftThetaHLL₁₀₉ cyclicShiftThetaHLL₁₀₇ cyclicShiftThetaHLSeg₆₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₆₀_eq_HLL₁₀₉_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₆₀ R R' S S' = cyclicShiftThetaHLL₁₀₉ R R' S S' := by
  rw [thetaHLSeg₆₀_eq_HLL₁₀₈, thetaHLL₁₀₈_eq_HLL₁₀₉]

/-- `HLSeg₆₁` with `HLSeg₆₀` cut into segments. -/
def cyclicShiftThetaHLL₁₁₀ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLL₁₀₉ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₆₁_eq_HLL₁₁₀ (R R' S S' : B) : cyclicShiftThetaHLSeg₆₁ R R' S S' = cyclicShiftThetaHLL₁₁₀ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₆₁ cyclicShiftThetaHLL₁₁₀
  rw [thetaHLSeg₆₀_eq_HLL₁₀₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₆₄ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLSeg₆₃ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₆₁` cut into segments. -/
def cyclicShiftThetaHLL₁₁₁ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ((assocUnit S' S (R' ⊗ R)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₆₄ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₁₀_eq_HLL₁₁₁ (R R' S S' : B) : cyclicShiftThetaHLL₁₁₀ R R' S S' = cyclicShiftThetaHLL₁₁₁ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₁₀ cyclicShiftThetaHLL₁₁₁ cyclicShiftThetaHLL₁₀₉ cyclicShiftThetaHLSeg₆₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₆₁_eq_HLL₁₁₁_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₆₁ R R' S S' = cyclicShiftThetaHLL₁₁₁ R R' S S' := by
  rw [thetaHLSeg₆₁_eq_HLL₁₁₀, thetaHLL₁₁₀_eq_HLL₁₁₁]

/-- `HLF₃₃` with `HLSeg₆₁` cut into segments. -/
def cyclicShiftThetaHLL₁₁₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLPair₁₇x R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₁₁ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₃_eq_HLL₁₁₂ (R R' S S' : B) : cyclicShiftThetaHLF₃₃ R R' S S' = cyclicShiftThetaHLL₁₁₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₃ cyclicShiftThetaHLL₁₁₂
  rw [thetaHLSeg₆₁_eq_HLL₁₁₁_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₁₅ (R R' S S' : B) := (assocUnit S' S (R' ⊗ R)) ≪≫ ((assocUnit S' S (R' ⊗ R)).symm)

theorem thetaHLPairC₁₅_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₁₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2 and SL-R, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₃₄g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLPair₁₇Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftThetaHLPairC₁₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₆₄ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₁₂_eq_HLF₃₄g (R R' S S' : B) : cyclicShiftThetaHLL₁₁₂ R R' S S' = cyclicShiftThetaHLF₃₄g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₁₂ cyclicShiftThetaHLF₃₄g cyclicShiftThetaHLPair₁₇x cyclicShiftThetaHLL₁₁₁ cyclicShiftThetaHLPairC₁₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 16. -/
def cyclicShiftThetaHLF₃₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLPair₁₇Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₆₄ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₃₄g_eq_HLF₃₄ (R R' S S' : B) : cyclicShiftThetaHLF₃₄g R R' S S' = cyclicShiftThetaHLF₃₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₃₄g cyclicShiftThetaHLF₃₄
  rw [thetaHLPairC₁₅_eq]

theorem thetaHLF₃₃_eq_HLF₃₄_d (R R' S S' : B) : cyclicShiftThetaHLF₃₃ R R' S S' = cyclicShiftThetaHLF₃₄ R R' S S' := by
  rw [thetaHLF₃₃_eq_HLL₁₁₂, thetaHLL₁₁₂_eq_HLF₃₄g, thetaHLF₃₄g_eq_HLF₃₄]

/-- `HLD₇₉` with `HLF₃₃` replaced by `HLF₃₄`. -/
def cyclicShiftThetaHLD₈₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₃₄ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₇₉_eq_HLD₈₁ (R R' S S' : B) : cyclicShiftThetaHLD₇₉ R R' S S' = cyclicShiftThetaHLD₈₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₇₉ cyclicShiftThetaHLD₈₁
  rw [thetaHLF₃₃_eq_HLF₃₄_d]

/-- `HLD₈₀` with `HLD₇₉` replaced by `HLD₈₁`. -/
def cyclicShiftThetaHLD₈₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₈₁ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₈₀_eq_HLD₈₂ (R R' S S' : B) : cyclicShiftThetaHLD₈₀ R R' S S' = cyclicShiftThetaHLD₈₂ R R' S S' := by
  unfold cyclicShiftThetaHLD₈₀ cyclicShiftThetaHLD₈₂
  rw [thetaHLD₇₉_eq_HLD₈₁]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₁₈ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ((tensorIdLeft S' S (braid R R')).symm)) ≪≫ whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₁₈x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLPair₁₄X R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ((tensorIdLeft S' S (braid R R')).symm))

theorem thetaHLPair₁₈_eq (R R' S S' : B) : cyclicShiftThetaHLPair₁₈ R R' S S' = cyclicShiftThetaHLPair₁₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2 and SL-R, reduction step 17 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₃₅g (R R' S S' : B) :
    ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLPair₁₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (tensorIdLeft S' S (braid R R')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
