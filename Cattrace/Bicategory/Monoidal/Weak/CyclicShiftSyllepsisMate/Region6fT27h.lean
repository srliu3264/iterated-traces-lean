import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27g

/-!
# Region 6f, Θ-half, Stage 3, part 27 — the head against r3–r6: `thetaHead_eq_reduce₀` — part 8 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H5–H8). `cyclicShiftThetaHeadE₁` (Region6fT26p: the head behind r1, r2 followed by Ω, in elementary cells) is compared with the steps r3–r6 of the canonical reduction: the chain `cyclicShiftThetaHL₀ = HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` on `Word₀₂` is reduced to the identity. Bricks: **KYB′#2** `braid_kill_through_yangBaxter_second_eq_tensorRight R S S' R'` (the head's Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'` with the kill of `ν_{S',S}` becomes r3's `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` with the kill in the slot `(− ⊗ R) ⊗ R'`; H5), **SL-R** `whiskerRightEquivCounit_nested_eq (syllepsis S' S) R R'` (that kill is the block kill in the slot `− ⊗ (R ⊗ R')`), **FN#2** `braid_kill_through_interchange_left_eq S' S R R'` (the head's far move `(braidInterchange S R S' R')⁻¹` with the block kill becomes r4's `braidInterchange S' R S R'` with the block kill in the slot `− ⊗ (R' ⊗ R)`; H7), **SL-R** at `(R', R)` on the inverse of r5's kill. Everything else — H6 (the far move past r3's Yang–Baxter) and H8 (Ω and the frames against r6: the pentagonators `R S' S R'`, `S' R S R'`, `S' S R R'`, and against r5, r4, r3: `S S' R' R`, `S S' R R'`, `S R S' R'`) — is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer. `cyclicShiftReduce₀Step6` ends at the def `cyclicShiftMinWord`; its copy `cyclicShiftThetaStep6E` has the seven letters in its type (`reduce₀Step6_eq_E`, by `rfl`). Result: **`thetaHead_eq_reduce₀`**. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h7.py`).

This module:
* reduction step 20: cancel whiskerLeftEquivUnit S' (assocUnit R S R') with step 24 (right, 1 runs)
* reduction step 21: cancel assocNat (𝟙 S') (braid R S) (𝟙 R') with step 23 (right, 1 runs)
* reduction step 22: cancel assocUnit S' (S ⊗ R) R' with step 22 (right, 1 runs)
* **FN#2** (`braid_kill_through_interchange_left_eq S' S R R'`, BrickKillInterchange): the far move `(braidInterchange S R S' R')⁻¹` and the block kill in the slot `− ⊗ (R ⊗ R')` become r4's far move `braidInterchange S' R S R'` and the block kill in the slot `− ⊗ (R' ⊗ R)`
* SL-R at `(syllepsis S' S, R', R)` on the inverse of r5's kill: the inverse block kill in the slot `− ⊗ (R' ⊗ R)` behind `a_{S'⊗S,R',R}`, two unit constraints, two first-slot naturalities of `a`

Continued in Region6fT27i.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₃₈_eq_HLF₄₂g (R R' S S' : B) : cyclicShiftThetaHLL₁₃₈ R R' S S' = cyclicShiftThetaHLF₄₂g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₃₈ cyclicShiftThetaHLF₄₂g cyclicShiftThetaHLPair₂₁x cyclicShiftThetaHLL₁₃₇ cyclicShiftThetaHLPairC₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 20. -/
def cyclicShiftThetaHLF₄₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₃ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₆ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₂g_eq_HLF₄₂ (R R' S S' : B) : cyclicShiftThetaHLF₄₂g R R' S S' = cyclicShiftThetaHLF₄₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₂g cyclicShiftThetaHLF₄₂
  rw [thetaHLPairC₁₈_eq]

theorem thetaHLF₄₁_eq_HLF₄₂_d (R R' S S' : B) : cyclicShiftThetaHLF₄₁ R R' S S' = cyclicShiftThetaHLF₄₂ R R' S S' := by
  rw [thetaHLF₄₁_eq_HLL₁₃₈, thetaHLL₁₃₈_eq_HLF₄₂g, thetaHLF₄₂g_eq_HLF₄₂]

/-- `HLD₉₇` with `HLF₄₁` replaced by `HLF₄₂`. -/
def cyclicShiftThetaHLD₉₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₄₂ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₉₇_eq_HLD₉₉ (R R' S S' : B) : cyclicShiftThetaHLD₉₇ R R' S S' = cyclicShiftThetaHLD₉₉ R R' S S' := by
  unfold cyclicShiftThetaHLD₉₇ cyclicShiftThetaHLD₉₉
  rw [thetaHLF₄₁_eq_HLF₄₂_d]

/-- `HLD₉₈` with `HLD₉₇` replaced by `HLD₉₉`. -/
def cyclicShiftThetaHLD₁₀₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₉₉ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₉₈_eq_HLD₁₀₀ (R R' S S' : B) : cyclicShiftThetaHLD₉₈ R R' S S' = cyclicShiftThetaHLD₁₀₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₉₈ cyclicShiftThetaHLD₁₀₀
  rw [thetaHLD₉₇_eq_HLD₉₉]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₂₂ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R')) (assocNat (𝟙 S') (braid R S) (𝟙 R'))) ≪≫ whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₂₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R')) (assocNat (𝟙 S') (braid R S) (𝟙 R')))

theorem thetaHLPair₂₂_eq (R R' S S' : B) : cyclicShiftThetaHLPair₂₂ R R' S S' = cyclicShiftThetaHLPair₂₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2 and SL-R, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₄₃g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₂ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₆ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₄₂_eq_HLF₄₃g (R R' S S' : B) : cyclicShiftThetaHLF₄₂ R R' S S' = cyclicShiftThetaHLF₄₃g R R' S S' := by
  unfold cyclicShiftThetaHLF₄₂ cyclicShiftThetaHLF₄₃g cyclicShiftThetaHLSeg₇₃ cyclicShiftThetaHLPair₂₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 21. -/
def cyclicShiftThetaHLF₄₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₂x R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₆ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₃g_eq_HLF₄₃ (R R' S S' : B) : cyclicShiftThetaHLF₄₃g R R' S S' = cyclicShiftThetaHLF₄₃ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₃g cyclicShiftThetaHLF₄₃
  rw [thetaHLPair₂₂_eq]

theorem thetaHLF₄₂_eq_HLF₄₃_d (R R' S S' : B) : cyclicShiftThetaHLF₄₂ R R' S S' = cyclicShiftThetaHLF₄₃ R R' S S' := by
  rw [thetaHLF₄₂_eq_HLF₄₃g, thetaHLF₄₃g_eq_HLF₄₃]

/-- `HLD₉₉` with `HLF₄₂` replaced by `HLF₄₃`. -/
def cyclicShiftThetaHLD₁₀₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₄₃ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₉₉_eq_HLD₁₀₁ (R R' S S' : B) : cyclicShiftThetaHLD₉₉ R R' S S' = cyclicShiftThetaHLD₁₀₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₉₉ cyclicShiftThetaHLD₁₀₁
  rw [thetaHLF₄₂_eq_HLF₄₃_d]

/-- `HLD₁₀₀` with `HLD₉₉` replaced by `HLD₁₀₁`. -/
def cyclicShiftThetaHLD₁₀₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₀₁ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₀_eq_HLD₁₀₂ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₀ R R' S S' = cyclicShiftThetaHLD₁₀₂ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₀ cyclicShiftThetaHLD₁₀₂
  rw [thetaHLD₉₉_eq_HLD₁₀₁]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₇₇ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ((assocUnit S' (S ⊗ R) R').symm) ≪⊗≫
    whiskerRightIso (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₅` cut into segments. -/
def cyclicShiftThetaHLL₁₃₉ (R R' S S' : B) :
    (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) (assocInv S' (S ⊗ R) R')) ≪⊗≫
    cyclicShiftThetaHLSeg₇₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₇₅_eq_HLL₁₃₉ (R R' S S' : B) : cyclicShiftThetaHLSeg₇₅ R R' S S' = cyclicShiftThetaHLL₁₃₉ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₇₅ cyclicShiftThetaHLL₁₃₉ cyclicShiftThetaHLSeg₇₄ cyclicShiftThetaHLSeg₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₇₅_eq_HLL₁₃₉_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₇₅ R R' S S' = cyclicShiftThetaHLL₁₃₉ R R' S S' := by
  rw [thetaHLSeg₇₅_eq_HLL₁₃₉]

/-- `HLSeg₇₆` with `HLSeg₇₅` cut into segments. -/
def cyclicShiftThetaHLL₁₄₀ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLL₁₃₉ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₇₆_eq_HLL₁₄₀ (R R' S S' : B) : cyclicShiftThetaHLSeg₇₆ R R' S S' = cyclicShiftThetaHLL₁₄₀ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₇₆ cyclicShiftThetaHLL₁₄₀
  rw [thetaHLSeg₇₅_eq_HLL₁₃₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₇₈ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (cyclicShiftThetaHLSeg₇₇ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₆` cut into segments. -/
def cyclicShiftThetaHLL₁₄₁ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) (assocInv S' (S ⊗ R) R')) ≪⊗≫
    cyclicShiftThetaHLSeg₇₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₄₀_eq_HLL₁₄₁ (R R' S S' : B) : cyclicShiftThetaHLL₁₄₀ R R' S S' = cyclicShiftThetaHLL₁₄₁ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₄₀ cyclicShiftThetaHLL₁₄₁ cyclicShiftThetaHLL₁₃₉ cyclicShiftThetaHLSeg₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₇₆_eq_HLL₁₄₁_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₇₆ R R' S S' = cyclicShiftThetaHLL₁₄₁ R R' S S' := by
  rw [thetaHLSeg₇₆_eq_HLL₁₄₀, thetaHLL₁₄₀_eq_HLL₁₄₁]

/-- `HLF₄₃` with `HLSeg₇₆` cut into segments. -/
def cyclicShiftThetaHLL₁₄₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₂x R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₁₄₁ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₃_eq_HLL₁₄₂ (R R' S S' : B) : cyclicShiftThetaHLF₄₃ R R' S S' = cyclicShiftThetaHLL₁₄₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₃ cyclicShiftThetaHLL₁₄₂
  rw [thetaHLSeg₇₆_eq_HLL₁₄₁_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₁₉ (R R' S S' : B) := (assocNat (𝟙 S') (braid R S) (𝟙 R')) ≪≫ ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm)

theorem thetaHLPairC₁₉_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₁₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2 and SL-R, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₄₄g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPairC₁₉ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₈ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₄₂_eq_HLF₄₄g (R R' S S' : B) : cyclicShiftThetaHLL₁₄₂ R R' S S' = cyclicShiftThetaHLF₄₄g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₄₂ cyclicShiftThetaHLF₄₄g cyclicShiftThetaHLPair₂₂x cyclicShiftThetaHLL₁₄₁ cyclicShiftThetaHLPairC₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 21. -/
def cyclicShiftThetaHLF₄₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₈ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₄g_eq_HLF₄₄ (R R' S S' : B) : cyclicShiftThetaHLF₄₄g R R' S S' = cyclicShiftThetaHLF₄₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₄g cyclicShiftThetaHLF₄₄
  rw [thetaHLPairC₁₉_eq]

theorem thetaHLF₄₃_eq_HLF₄₄_d (R R' S S' : B) : cyclicShiftThetaHLF₄₃ R R' S S' = cyclicShiftThetaHLF₄₄ R R' S S' := by
  rw [thetaHLF₄₃_eq_HLL₁₄₂, thetaHLL₁₄₂_eq_HLF₄₄g, thetaHLF₄₄g_eq_HLF₄₄]

/-- `HLD₁₀₁` with `HLF₄₃` replaced by `HLF₄₄`. -/
def cyclicShiftThetaHLD₁₀₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₄₄ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₁_eq_HLD₁₀₃ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₁ R R' S S' = cyclicShiftThetaHLD₁₀₃ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₁ cyclicShiftThetaHLD₁₀₃
  rw [thetaHLF₄₃_eq_HLF₄₄_d]

/-- `HLD₁₀₂` with `HLD₁₀₁` replaced by `HLD₁₀₃`. -/
def cyclicShiftThetaHLD₁₀₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₀₃ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₂_eq_HLD₁₀₄ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₂ R R' S S' = cyclicShiftThetaHLD₁₀₄ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₂ cyclicShiftThetaHLD₁₀₄
  rw [thetaHLD₁₀₁_eq_HLD₁₀₃]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₂₃ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (assocUnit S' (S ⊗ R) R')) ≪≫ whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₂₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (assocUnit S' (S ⊗ R) R'))

theorem thetaHLPair₂₃_eq (R R' S S' : B) : cyclicShiftThetaHLPair₂₃ R R' S S' = cyclicShiftThetaHLPair₂₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After KYB′#2 and SL-R, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₄₅g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₃ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₈ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₄₄_eq_HLF₄₅g (R R' S S' : B) : cyclicShiftThetaHLF₄₄ R R' S S' = cyclicShiftThetaHLF₄₅g R R' S S' := by
  unfold cyclicShiftThetaHLF₄₄ cyclicShiftThetaHLF₄₅g cyclicShiftThetaHLPair₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 22. -/
def cyclicShiftThetaHLF₄₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₃x R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₈ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₅g_eq_HLF₄₅ (R R' S S' : B) : cyclicShiftThetaHLF₄₅g R R' S S' = cyclicShiftThetaHLF₄₅ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₅g cyclicShiftThetaHLF₄₅
  rw [thetaHLPair₂₃_eq]

theorem thetaHLF₄₄_eq_HLF₄₅_d (R R' S S' : B) : cyclicShiftThetaHLF₄₄ R R' S S' = cyclicShiftThetaHLF₄₅ R R' S S' := by
  rw [thetaHLF₄₄_eq_HLF₄₅g, thetaHLF₄₅g_eq_HLF₄₅]

/-- `HLD₁₀₃` with `HLF₄₄` replaced by `HLF₄₅`. -/
def cyclicShiftThetaHLD₁₀₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₄₅ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₃_eq_HLD₁₀₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₃ R R' S S' = cyclicShiftThetaHLD₁₀₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₃ cyclicShiftThetaHLD₁₀₅
  rw [thetaHLF₄₄_eq_HLF₄₅_d]

/-- `HLD₁₀₄` with `HLD₁₀₃` replaced by `HLD₁₀₅`. -/
def cyclicShiftThetaHLD₁₀₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₀₅ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₄_eq_HLD₁₀₆ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₄ R R' S S' = cyclicShiftThetaHLD₁₀₆ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₄ cyclicShiftThetaHLD₁₀₆
  rw [thetaHLD₁₀₃_eq_HLD₁₀₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₇₉ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (assocInvNat (braid R S') (𝟙 S) (𝟙 R')) ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `HLSeg₇₈` cut into segments. -/
def cyclicShiftThetaHLL₁₄₃ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ((assocUnit S' (S ⊗ R) R').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₇₉ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₇₈_eq_HLL₁₄₃ (R R' S S' : B) : cyclicShiftThetaHLSeg₇₈ R R' S S' = cyclicShiftThetaHLL₁₄₃ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₇₈ cyclicShiftThetaHLL₁₄₃ cyclicShiftThetaHLSeg₇₇ cyclicShiftThetaHLSeg₇₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₇₈_eq_HLL₁₄₃_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₇₈ R R' S S' = cyclicShiftThetaHLL₁₄₃ R R' S S' := by
  rw [thetaHLSeg₇₈_eq_HLL₁₄₃]

/-- `HLF₄₅` with `HLSeg₇₈` cut into segments. -/
def cyclicShiftThetaHLL₁₄₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₃x R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₁₄₃ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₅_eq_HLL₁₄₄ (R R' S S' : B) : cyclicShiftThetaHLF₄₅ R R' S S' = cyclicShiftThetaHLL₁₄₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₅ cyclicShiftThetaHLL₁₄₄
  rw [thetaHLSeg₇₈_eq_HLL₁₄₃_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₂₀ (R R' S S' : B) := (assocUnit S' (S ⊗ R) R') ≪≫ ((assocUnit S' (S ⊗ R) R').symm)

theorem thetaHLPairC₂₀_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₂₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After KYB′#2 and SL-R, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₄₆g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPairC₂₀ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₉ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₄₄_eq_HLF₄₆g (R R' S S' : B) : cyclicShiftThetaHLL₁₄₄ R R' S S' = cyclicShiftThetaHLF₄₆g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₄₄ cyclicShiftThetaHLF₄₆g cyclicShiftThetaHLPair₂₃x cyclicShiftThetaHLL₁₄₃ cyclicShiftThetaHLPairC₂₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After KYB′#2 and SL-R, reduction step 22. -/
def cyclicShiftThetaHLF₄₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (𝟙 _)) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₇₉ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₆g_eq_HLF₄₆ (R R' S S' : B) : cyclicShiftThetaHLF₄₆g R R' S S' = cyclicShiftThetaHLF₄₆ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₆g cyclicShiftThetaHLF₄₆
  rw [thetaHLPairC₂₀_eq]

theorem thetaHLF₄₅_eq_HLF₄₆_d (R R' S S' : B) : cyclicShiftThetaHLF₄₅ R R' S S' = cyclicShiftThetaHLF₄₆ R R' S S' := by
  rw [thetaHLF₄₅_eq_HLL₁₄₄, thetaHLL₁₄₄_eq_HLF₄₆g, thetaHLF₄₆g_eq_HLF₄₆]

/-- `HLD₁₀₅` with `HLF₄₅` replaced by `HLF₄₆`. -/
def cyclicShiftThetaHLD₁₀₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₄₆ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₅_eq_HLD₁₀₇ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₅ R R' S S' = cyclicShiftThetaHLD₁₀₇ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₅ cyclicShiftThetaHLD₁₀₇
  rw [thetaHLF₄₅_eq_HLF₄₆_d]

/-- `HLD₁₀₆` with `HLD₁₀₅` replaced by `HLD₁₀₇`. -/
def cyclicShiftThetaHLD₁₀₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₀₇ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₆_eq_HLD₁₀₈ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₆ R R' S S' = cyclicShiftThetaHLD₁₀₈ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₆ cyclicShiftThetaHLD₁₀₈
  rw [thetaHLD₁₀₅_eq_HLD₁₀₇]

/-- `a•`'s naturality cell `assocInvNat (braid R S') (𝟙 S) (𝟙 R')` read as the vertical mate of `a`'s. -/
def cyclicShiftThetaHLN₁ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≅
      ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') ((vmate (assocCounit (R ⊗ S') S R') (assocUnit (S' ⊗ R) S R') (assocNat (braid R S') (𝟙 S) (𝟙 R')).symm).symm) ≪⊗≫
    whiskerRightIso ((assocUnit (R ⊗ S') S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₇₉_eq_HLN₁ (R R' S S' : B) : cyclicShiftThetaHLSeg₇₉ R R' S S' = cyclicShiftThetaHLN₁ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₇₉ cyclicShiftThetaHLN₁
  rw [show assocInvNat (braid R S') (𝟙 S) (𝟙 R') = (vmate (assocCounit (R ⊗ S') S R') (assocUnit (S' ⊗ R) S R') (assocNat (braid R S') (𝟙 S) (𝟙 R')).symm).symm from by rw [← assocInvNat_symm_eq_vmate_weak, Iso.symm_symm_eq]]

/-- `HLF₄₆` with `HLSeg₇₉` replaced by `HLN₁`. -/
def cyclicShiftThetaHLD₁₀₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLPair₂₀Y R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (𝟙 _)) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLN₁ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₆_eq_HLD₁₀₉ (R R' S S' : B) : cyclicShiftThetaHLF₄₆ R R' S S' = cyclicShiftThetaHLD₁₀₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₆ cyclicShiftThetaHLD₁₀₉
  rw [thetaHLSeg₇₉_eq_HLN₁]

/-- `HLD₁₀₇` with `HLF₄₆` replaced by `HLD₁₀₉`. -/
def cyclicShiftThetaHLD₁₁₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (Iso.refl (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₀₉ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₇_eq_HLD₁₁₀ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₇ R R' S S' = cyclicShiftThetaHLD₁₁₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₇ cyclicShiftThetaHLD₁₁₀
  rw [thetaHLF₄₆_eq_HLD₁₀₉]

/-- `HLD₁₀₈` with `HLD₁₀₇` replaced by `HLD₁₁₀`. -/
def cyclicShiftThetaHLD₁₁₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₁₀ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₀₈_eq_HLD₁₁₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₀₈ R R' S S' = cyclicShiftThetaHLD₁₁₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₀₈ cyclicShiftThetaHLD₁₁₁
  rw [thetaHLD₁₀₇_eq_HLD₁₁₀]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₈₀ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R) R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S S' R R') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso ((assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso (tensorIdRight (braid S S') R' R) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₃` cut into segments. -/
def cyclicShiftThetaHLL₁₄₅ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₈₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso ((braidInterchange S R S' R').symm) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₃_eq_HLL₁₄₅ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃ R R' S S' = cyclicShiftThetaHLL₁₄₅ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₃ cyclicShiftThetaHLL₁₄₅ cyclicShiftThetaHLSeg₈₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₃_eq_HLL₁₄₅_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃ R R' S S' = cyclicShiftThetaHLL₁₄₅ R R' S S' := by
  rw [thetaHLSeg₁₃_eq_HLL₁₄₅]

/-- `HLSeg₁₄` with `HLSeg₁₃` cut into segments. -/
def cyclicShiftThetaHLL₁₄₆ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₄_eq_HLL₁₄₆ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₄ R R' S S' = cyclicShiftThetaHLL₁₄₆ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₄ cyclicShiftThetaHLL₁₄₆
  rw [thetaHLSeg₁₃_eq_HLL₁₄₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₈₁ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₈₀ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₄` cut into segments. -/
def cyclicShiftThetaHLL₁₄₇ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₈₁ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso ((braidInterchange S R S' R').symm) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₄₆_eq_HLL₁₄₇ (R R' S S' : B) : cyclicShiftThetaHLL₁₄₆ R R' S S' = cyclicShiftThetaHLL₁₄₇ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₄₆ cyclicShiftThetaHLL₁₄₇ cyclicShiftThetaHLL₁₄₅ cyclicShiftThetaHLSeg₈₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₄_eq_HLL₁₄₇_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₄ R R' S S' = cyclicShiftThetaHLL₁₄₇ R R' S S' := by
  rw [thetaHLSeg₁₄_eq_HLL₁₄₆, thetaHLL₁₄₆_eq_HLL₁₄₇]

/-- `HLSeg₁₅` with `HLSeg₁₄` cut into segments. -/
def cyclicShiftThetaHLL₁₄₈ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₄₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₅_eq_HLL₁₄₈ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₅ R R' S S' = cyclicShiftThetaHLL₁₄₈ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₅ cyclicShiftThetaHLL₁₄₈
  rw [thetaHLSeg₁₄_eq_HLL₁₄₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₈₂ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₈₁ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₅` cut into segments. -/
def cyclicShiftThetaHLL₁₄₉ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₈₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso ((braidInterchange S R S' R').symm) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₄₈_eq_HLL₁₄₉ (R R' S S' : B) : cyclicShiftThetaHLL₁₄₈ R R' S S' = cyclicShiftThetaHLL₁₄₉ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₄₈ cyclicShiftThetaHLL₁₄₉ cyclicShiftThetaHLL₁₄₇ cyclicShiftThetaHLSeg₈₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₅_eq_HLL₁₄₉_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₅ R R' S S' = cyclicShiftThetaHLL₁₄₉ R R' S S' := by
  rw [thetaHLSeg₁₅_eq_HLL₁₄₈, thetaHLL₁₄₈_eq_HLL₁₄₉]

/-- `HLD₁₁₁` with `HLSeg₁₅` cut into segments. -/
def cyclicShiftThetaHLL₁₅₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLL₁₄₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((braid S S' ⊗ₘ 𝟙 (R ⊗ R')))) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₁₀ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₁₁_eq_HLL₁₅₀ (R R' S S' : B) : cyclicShiftThetaHLD₁₁₁ R R' S S' = cyclicShiftThetaHLL₁₅₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₁₁ cyclicShiftThetaHLL₁₅₀
  rw [thetaHLSeg₁₅_eq_HLL₁₄₉_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₂₄ (R R' S S' : B) := whiskerLeftIso _ ((braidInterchange S R S' R').symm) ≪≫ whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₂₄x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') _ ≪≫ whiskerLeftIso _ ((braidInterchange S R S' R').symm)

theorem thetaHLPair₂₄_eq (R R' S S' : B) : cyclicShiftThetaHLPair₂₄ R R' S S' = cyclicShiftThetaHLPair₂₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The far move moved next to the block kill — the cells of the step gathered. -/
def cyclicShiftThetaHLF₄₇g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₂₄ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₁₀ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₅₀_eq_HLF₄₇g (R R' S S' : B) : cyclicShiftThetaHLL₁₅₀ R R' S S' = cyclicShiftThetaHLF₄₇g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₅₀ cyclicShiftThetaHLF₄₇g cyclicShiftThetaHLL₁₄₉ cyclicShiftThetaHLPair₂₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The far move moved next to the block kill. -/
def cyclicShiftThetaHLF₄₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₂₄x R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLD₁₁₀ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₇g_eq_HLF₄₇ (R R' S S' : B) : cyclicShiftThetaHLF₄₇g R R' S S' = cyclicShiftThetaHLF₄₇ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₇g cyclicShiftThetaHLF₄₇
  rw [thetaHLPair₂₄_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₈₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₀₉ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftThetaHLSeg₁₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLD₁₁₀` cut into segments. -/
def cyclicShiftThetaHLL₁₅₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₈₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLD₁₁₀_eq_HLL₁₅₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₁₀ R R' S S' = cyclicShiftThetaHLL₁₅₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₁₀ cyclicShiftThetaHLL₁₅₁ cyclicShiftThetaHLSeg₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLD₁₁₀_eq_HLL₁₅₁_cut (R R' S S' : B) : cyclicShiftThetaHLD₁₁₀ R R' S S' = cyclicShiftThetaHLL₁₅₁ R R' S S' := by
  rw [thetaHLD₁₁₀_eq_HLL₁₅₁]

/-- `HLF₄₇` with `HLD₁₁₀` cut into segments. -/
def cyclicShiftThetaHLL₁₅₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₂₄x R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLL₁₅₁ R R' S S' ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₄₇_eq_HLL₁₅₂ (R R' S S' : B) : cyclicShiftThetaHLF₄₇ R R' S S' = cyclicShiftThetaHLL₁₅₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₄₇ cyclicShiftThetaHLL₁₅₂
  rw [thetaHLD₁₁₀_eq_HLL₁₅₁_cut]

/-- FN#2 at `(S', S, R, R')` — the cells of the step gathered. -/
def cyclicShiftThetaHLB₃g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((Iso.refl _ ≪⊗≫ whiskerLeftIso (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) (braidInterchange S R S' R').symm ≪⊗≫ whiskerRightIso (whiskerRightEquivCounit (syllepsis S' S) (R ⊗ R')) (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≪⊗≫ Iso.refl _ : (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≅ 𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₈₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₅₂_eq_HLB₃g (R R' S S' : B) : cyclicShiftThetaHLL₁₅₂ R R' S S' = cyclicShiftThetaHLB₃g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₅₂ cyclicShiftThetaHLB₃g cyclicShiftThetaHLPair₂₄x cyclicShiftThetaHLL₁₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- FN#2 at `(S', S, R, R')`. -/
def cyclicShiftThetaHLB₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange S' R S R') (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ S) ⊗ₘ braid R R') (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)) ≪⊗≫ Iso.refl _ : (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≅ 𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₈₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLB₃g_eq_HLB₃ (R R' S S' : B) : cyclicShiftThetaHLB₃g R R' S S' = cyclicShiftThetaHLB₃ R R' S S' := by
  unfold cyclicShiftThetaHLB₃g cyclicShiftThetaHLB₃
  rw [braid_kill_through_interchange_left_eq S' S R R']

/-- SL-R at `(syllepsis S' S, R', R)`: the nested kill in the slot `(− ⊗ R') ⊗ R` against the block kill in the slot `− ⊗ (R' ⊗ R)`, the two first-slot naturalities of `a` and two unit constraints — the cells of the step gathered. -/
def cyclicShiftThetaHLB₄g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange S' R S R') (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ S) ⊗ₘ braid R R') (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)) ≪⊗≫ Iso.refl _ : (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≅ 𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₀₉ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) ((whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' S) R') R) (assoc (S' ⊗ S) R' R) ≪≫ λ_ (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid S' S) R' R).symm (assocInv (S ⊗ S') R' R) ≪≫ assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R)) (whiskerRightIso ((pentRev S S' R' R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLB₃_eq_HLB₄g (R R' S S' : B) : cyclicShiftThetaHLB₃ R R' S S' = cyclicShiftThetaHLB₄g R R' S S' := by
  unfold cyclicShiftThetaHLB₃ cyclicShiftThetaHLB₄g cyclicShiftThetaHLSeg₈₃ cyclicShiftThetaHLSeg₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- SL-R at `(syllepsis S' S, R', R)`: the nested kill in the slot `(− ⊗ R') ⊗ R` against the block kill in the slot `− ⊗ (R' ⊗ R)`, the two first-slot naturalities of `a` and two unit constraints. -/
def cyclicShiftThetaHLB₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange S' R S R') (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ S) ⊗ₘ braid R R') (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)) ≪⊗≫ Iso.refl _ : (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≅ 𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₀₉ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ((whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ((whiskerRightIso (tensorIdRight (braid S' S) R' R) (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) (tensorIdRight (braid S S') R' R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (whiskerRightIso ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ((assocNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid S' S) R' R).symm (assocInv (S ⊗ S') R' R) ≪≫ assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R)) (whiskerRightIso ((pentRev S S' R' R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLF₂₄ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
