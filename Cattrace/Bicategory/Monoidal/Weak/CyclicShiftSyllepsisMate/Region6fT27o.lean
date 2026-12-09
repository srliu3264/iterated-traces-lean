import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27n

/-!
# Region 6f, Θ-half, Stage 3, part 27 — the head against r3–r6: `thetaHead_eq_reduce₀` — part 15 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H5–H8). `cyclicShiftThetaHeadE₁` (Region6fT26p: the head behind r1, r2 followed by Ω, in elementary cells) is compared with the steps r3–r6 of the canonical reduction: the chain `cyclicShiftThetaHL₀ = HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` on `Word₀₂` is reduced to the identity. Bricks: **KYB′#2** `braid_kill_through_yangBaxter_second_eq_tensorRight R S S' R'` (the head's Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'` with the kill of `ν_{S',S}` becomes r3's `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` with the kill in the slot `(− ⊗ R) ⊗ R'`; H5), **SL-R** `whiskerRightEquivCounit_nested_eq (syllepsis S' S) R R'` (that kill is the block kill in the slot `− ⊗ (R ⊗ R')`), **FN#2** `braid_kill_through_interchange_left_eq S' S R R'` (the head's far move `(braidInterchange S R S' R')⁻¹` with the block kill becomes r4's `braidInterchange S' R S R'` with the block kill in the slot `− ⊗ (R' ⊗ R)`; H7), **SL-R** at `(R', R)` on the inverse of r5's kill. Everything else — H6 (the far move past r3's Yang–Baxter) and H8 (Ω and the frames against r6: the pentagonators `R S' S R'`, `S' R S R'`, `S' S R R'`, and against r5, r4, r3: `S S' R' R`, `S S' R R'`, `S R S' R'`) — is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer. `cyclicShiftReduce₀Step6` ends at the def `cyclicShiftMinWord`; its copy `cyclicShiftThetaStep6E` has the seven letters in its type (`reduce₀Step6_eq_E`, by `rfl`). Result: **`thetaHead_eq_reduce₀`**. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h7.py`).

This module:
* reduction step 24: exchange blocks [0,6) and [6,10) (L) to enable a cancellation
* reduction step 25: slide (assocCounit S S' (R' ⊗ R)).symm before, then cancel; cancel assocUnit S S' (R' ⊗ R) with step 10 (right, 1 runs)
* reduction step 26: slide (assocCounit (S ⊗ S') R' R).symm before, then cancel; cancel pentagonator S S' R' R with step 5 (right, 1 runs)
* reduction step 27: cancel assocUnit (S ⊗ S') R' R with step 7 (right, 1 runs)
* reduction step 28: slide (whiskerLeftEquivCounit S (assocCounit S' R' R)).symm after, then cancel; cancel whiskerLeftEquivUnit S (assocUnit S' R' R) with step 3 (right, 1 runs)
* reduction step 29: slide (assocCounit S (S' ⊗ R') R).symm after, then cancel; cancel assocUnit S (S' ⊗ R') R with step 2 (right, 1 runs)

Continued in Region6fT27p.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₃₅_eq_HLF₉₆g (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₅ R R' S S' = cyclicShiftThetaHLF₉₆g R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₃₅ cyclicShiftThetaHLF₉₆g cyclicShiftThetaHLPair₄₈ cyclicShiftThetaHLPair₄₈X cyclicShiftThetaHLPair₄₈Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 24. -/
def cyclicShiftThetaHLF₉₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLPair₄₈x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₉₆g_eq_HLF₉₆ (R R' S S' : B) : cyclicShiftThetaHLF₉₆g R R' S S' = cyclicShiftThetaHLF₉₆ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₆g cyclicShiftThetaHLF₉₆
  rw [thetaHLPair₄₈_eq]

theorem thetaHLSeg₁₃₅_eq_HLF₉₆_d (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₅ R R' S S' = cyclicShiftThetaHLF₉₆ R R' S S' := by
  rw [thetaHLSeg₁₃₅_eq_HLF₉₆g, thetaHLF₉₆g_eq_HLF₉₆]

/-- `HLL₂₄₁` with `HLSeg₁₃₅` replaced by `HLF₉₆`. -/
def cyclicShiftThetaHLD₁₃₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₉₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₃₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLL₂₄₁_eq_HLD₁₃₆ (R R' S S' : B) : cyclicShiftThetaHLL₂₄₁ R R' S S' = cyclicShiftThetaHLD₁₃₆ R R' S S' := by
  unfold cyclicShiftThetaHLL₂₄₁ cyclicShiftThetaHLD₁₃₆
  rw [thetaHLSeg₁₃₅_eq_HLF₉₆_d]

theorem thetaHLPair₄₂Y_eq_HLD₁₃₆_d (R R' S S' : B) : cyclicShiftThetaHLPair₄₂Y R R' S S' = cyclicShiftThetaHLD₁₃₆ R R' S S' := by
  rw [thetaHLPair₄₂Y_eq_HLL₂₄₁_cut, thetaHLL₂₄₁_eq_HLD₁₃₆]

/-- `HLF₉₅` with `HLPair₄₂Y` replaced by `HLD₁₃₆`. -/
def cyclicShiftThetaHLD₁₃₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₃₆ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₉₅_eq_HLD₁₃₇ (R R' S S' : B) : cyclicShiftThetaHLF₉₅ R R' S S' = cyclicShiftThetaHLD₁₃₇ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₅ cyclicShiftThetaHLD₁₃₇
  rw [thetaHLPair₄₂Y_eq_HLD₁₃₆_d]

/-- After FN#2 and SL-R, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₉₇g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (λ_ (assoc S S' (R' ⊗ R)) ≪≫ (ρ_ (assoc S S' (R' ⊗ R))).symm ≪≫ whiskerLeftIso (assoc S S' (R' ⊗ R)) ((assocCounit S S' (R' ⊗ R)).symm) ≪≫ (α_ (assoc S S' (R' ⊗ R)) (assocInv S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R)) (whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₉₆_eq_HLF₉₇g (R R' S S' : B) : cyclicShiftThetaHLF₉₆ R R' S S' = cyclicShiftThetaHLF₉₇g R R' S S' := by
  unfold cyclicShiftThetaHLF₉₆ cyclicShiftThetaHLF₉₇g cyclicShiftThetaHLPair₄₈x cyclicShiftThetaHLPair₄₈X
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 25. -/
def cyclicShiftThetaHLF₉₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R)) (whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₉₇g_eq_HLF₉₇ (R R' S S' : B) : cyclicShiftThetaHLF₉₇g R R' S S' = cyclicShiftThetaHLF₉₇ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₇g cyclicShiftThetaHLF₉₇
  rw [show λ_ (assoc S S' (R' ⊗ R)) ≪≫ (ρ_ (assoc S S' (R' ⊗ R))).symm ≪≫ whiskerLeftIso (assoc S S' (R' ⊗ R)) ((assocCounit S S' (R' ⊗ R)).symm) ≪≫ (α_ (assoc S S' (R' ⊗ R)) (assocInv S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R))).symm = whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assoc S S' (R' ⊗ R)) from (whiskerRightIso_unit_eq_of_triangle (assocUnit S S' (R' ⊗ R)) (assocCounit S S' (R' ⊗ R)) (assocUnit_assocCounit_left S S' (R' ⊗ R))).symm]

theorem thetaHLF₉₆_eq_HLF₉₇_d (R R' S S' : B) : cyclicShiftThetaHLF₉₆ R R' S S' = cyclicShiftThetaHLF₉₇ R R' S S' := by
  rw [thetaHLF₉₆_eq_HLF₉₇g, thetaHLF₉₇g_eq_HLF₉₇]

/-- `HLD₁₃₆` with `HLF₉₆` replaced by `HLF₉₇`. -/
def cyclicShiftThetaHLD₁₃₈ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₉₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₃₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₃₆_eq_HLD₁₃₈ (R R' S S' : B) : cyclicShiftThetaHLD₁₃₆ R R' S S' = cyclicShiftThetaHLD₁₃₈ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₃₆ cyclicShiftThetaHLD₁₃₈
  rw [thetaHLF₉₆_eq_HLF₉₇_d]

/-- `HLD₁₃₇` with `HLD₁₃₆` replaced by `HLD₁₃₈`. -/
def cyclicShiftThetaHLD₁₃₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₃₈ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₃₇_eq_HLD₁₃₉ (R R' S S' : B) : cyclicShiftThetaHLD₁₃₇ R R' S S' = cyclicShiftThetaHLD₁₃₉ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₃₇ cyclicShiftThetaHLD₁₃₉
  rw [thetaHLD₁₃₆_eq_HLD₁₃₈]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHLPair₄₉Y (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₄₉ (R R' S S' : B) := whiskerRightIso (assocUnit S S' (R' ⊗ R)) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLPair₄₉Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₄₉x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLPair₄₉Y R R' S S') ≪≫ whiskerRightIso (assocUnit S S' (R' ⊗ R)) _

theorem thetaHLPair₄₉_eq (R R' S S' : B) : cyclicShiftThetaHLPair₄₉ R R' S S' = cyclicShiftThetaHLPair₄₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FN#2 and SL-R, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₉₈g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (cyclicShiftThetaHLPair₄₉ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₉₇_eq_HLF₉₈g (R R' S S' : B) : cyclicShiftThetaHLF₉₇ R R' S S' = cyclicShiftThetaHLF₉₈g R R' S S' := by
  unfold cyclicShiftThetaHLF₉₇ cyclicShiftThetaHLF₉₈g cyclicShiftThetaHLPair₄₉ cyclicShiftThetaHLPair₄₉Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 25. -/
def cyclicShiftThetaHLF₉₈ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (cyclicShiftThetaHLPair₄₉x R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₉₈g_eq_HLF₉₈ (R R' S S' : B) : cyclicShiftThetaHLF₉₈g R R' S S' = cyclicShiftThetaHLF₉₈ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₈g cyclicShiftThetaHLF₉₈
  rw [thetaHLPair₄₉_eq]

theorem thetaHLF₉₇_eq_HLF₉₈_d (R R' S S' : B) : cyclicShiftThetaHLF₉₇ R R' S S' = cyclicShiftThetaHLF₉₈ R R' S S' := by
  rw [thetaHLF₉₇_eq_HLF₉₈g, thetaHLF₉₈g_eq_HLF₉₈]

/-- `HLD₁₃₈` with `HLF₉₇` replaced by `HLF₉₈`. -/
def cyclicShiftThetaHLD₁₄₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₉₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₃₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₃₈_eq_HLD₁₄₀ (R R' S S' : B) : cyclicShiftThetaHLD₁₃₈ R R' S S' = cyclicShiftThetaHLD₁₄₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₃₈ cyclicShiftThetaHLD₁₄₀
  rw [thetaHLF₉₇_eq_HLF₉₈_d]

/-- `HLD₁₃₉` with `HLD₁₃₈` replaced by `HLD₁₄₀`. -/
def cyclicShiftThetaHLD₁₄₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₄₀ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₃₉_eq_HLD₁₄₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₃₉ R R' S S' = cyclicShiftThetaHLD₁₄₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₃₉ cyclicShiftThetaHLD₁₄₁
  rw [thetaHLD₁₃₈_eq_HLD₁₄₀]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₃₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (cyclicShiftThetaHLPair₄₉Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLF₉₈` cut into segments. -/
def cyclicShiftThetaHLL₂₄₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₃₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (assocUnit S S' (R' ⊗ R)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₉₈_eq_HLL₂₄₂ (R R' S S' : B) : cyclicShiftThetaHLF₉₈ R R' S S' = cyclicShiftThetaHLL₂₄₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₈ cyclicShiftThetaHLL₂₄₂ cyclicShiftThetaHLPair₄₉x cyclicShiftThetaHLSeg₁₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLF₉₈_eq_HLL₂₄₂_cut (R R' S S' : B) : cyclicShiftThetaHLF₉₈ R R' S S' = cyclicShiftThetaHLL₂₄₂ R R' S S' := by
  rw [thetaHLF₉₈_eq_HLL₂₄₂]

/-- `HLD₁₄₀` with `HLF₉₈` cut into segments. -/
def cyclicShiftThetaHLL₂₄₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLL₂₄₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₃₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₀_eq_HLL₂₄₃ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₀ R R' S S' = cyclicShiftThetaHLL₂₄₃ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₀ cyclicShiftThetaHLL₂₄₃
  rw [thetaHLF₉₈_eq_HLL₂₄₂_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₄₂ (R R' S S' : B) := (assocUnit S S' (R' ⊗ R)) ≪≫ ((assocUnit S S' (R' ⊗ R)).symm)

theorem thetaHLPairC₄₂_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₄₂ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₉₉g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₃₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHLPairC₄₂ R R' S S') (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₄₃_eq_HLF₉₉g (R R' S S' : B) : cyclicShiftThetaHLL₂₄₃ R R' S S' = cyclicShiftThetaHLF₉₉g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₄₃ cyclicShiftThetaHLF₉₉g cyclicShiftThetaHLL₂₄₂ cyclicShiftThetaHLSeg₁₃₆ cyclicShiftThetaHLPairC₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 25. -/
def cyclicShiftThetaHLF₉₉ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₃₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₉₉g_eq_HLF₉₉ (R R' S S' : B) : cyclicShiftThetaHLF₉₉g R R' S S' = cyclicShiftThetaHLF₉₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₉g cyclicShiftThetaHLF₉₉
  rw [thetaHLPairC₄₂_eq]

theorem thetaHLD₁₄₀_eq_HLF₉₉_d (R R' S S' : B) : cyclicShiftThetaHLD₁₄₀ R R' S S' = cyclicShiftThetaHLF₉₉ R R' S S' := by
  rw [thetaHLD₁₄₀_eq_HLL₂₄₃, thetaHLL₂₄₃_eq_HLF₉₉g, thetaHLF₉₉g_eq_HLF₉₉]

/-- `HLD₁₄₁` with `HLD₁₄₀` replaced by `HLF₉₉`. -/
def cyclicShiftThetaHLD₁₄₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLF₉₉ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₁_eq_HLD₁₄₂ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₁ R R' S S' = cyclicShiftThetaHLD₁₄₂ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₁ cyclicShiftThetaHLD₁₄₂
  rw [thetaHLD₁₄₀_eq_HLF₉₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₃₈ (R R' S S' : B) :
    assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    (whiskerRightEquivUnit (assocUnit S S' R') R).symm ≪⊗≫
    Iso.refl _

/-- `HLPair₄₉Y` cut into segments. -/
def cyclicShiftThetaHLL₂₄₄ (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPair₄₉Y_eq_HLL₂₄₄ (R R' S S' : B) : cyclicShiftThetaHLPair₄₉Y R R' S S' = cyclicShiftThetaHLL₂₄₄ R R' S S' := by
  unfold cyclicShiftThetaHLPair₄₉Y cyclicShiftThetaHLL₂₄₄ cyclicShiftThetaHLSeg₁₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPair₄₉Y_eq_HLL₂₄₄_cut (R R' S S' : B) : cyclicShiftThetaHLPair₄₉Y R R' S S' = cyclicShiftThetaHLL₂₄₄ R R' S S' := by
  rw [thetaHLPair₄₉Y_eq_HLL₂₄₄]

/-- `HLSeg₁₃₇` with `HLPair₄₉Y` cut into segments. -/
def cyclicShiftThetaHLL₂₄₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (cyclicShiftThetaHLL₂₄₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₃₇_eq_HLL₂₄₅ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₇ R R' S S' = cyclicShiftThetaHLL₂₄₅ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₃₇ cyclicShiftThetaHLL₂₄₅
  rw [thetaHLPair₄₉Y_eq_HLL₂₄₄_cut]

/-- After FN#2 and SL-R, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₀g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₄₅_eq_HLF₁₀₀g (R R' S S' : B) : cyclicShiftThetaHLL₂₄₅ R R' S S' = cyclicShiftThetaHLF₁₀₀g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₄₅ cyclicShiftThetaHLF₁₀₀g cyclicShiftThetaHLL₂₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 26. -/
def cyclicShiftThetaHLF₁₀₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₄₈Y R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (assocUnit (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₀g_eq_HLF₁₀₀ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₀g R R' S S' = cyclicShiftThetaHLF₁₀₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₀g cyclicShiftThetaHLF₁₀₀
  rw [show λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm = whiskerRightIso (assocUnit (S ⊗ S') R' R) (assoc (S ⊗ S') R' R) from (whiskerRightIso_unit_eq_of_triangle (assocUnit (S ⊗ S') R' R) (assocCounit (S ⊗ S') R' R) (assocUnit_assocCounit_left (S ⊗ S') R' R)).symm]

theorem thetaHLSeg₁₃₇_eq_HLF₁₀₀_d (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₇ R R' S S' = cyclicShiftThetaHLF₁₀₀ R R' S S' := by
  rw [thetaHLSeg₁₃₇_eq_HLL₂₄₅, thetaHLL₂₄₅_eq_HLF₁₀₀g, thetaHLF₁₀₀g_eq_HLF₁₀₀]

/-- `HLF₉₉` with `HLSeg₁₃₇` replaced by `HLF₁₀₀`. -/
def cyclicShiftThetaHLD₁₄₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₉₉_eq_HLD₁₄₃ (R R' S S' : B) : cyclicShiftThetaHLF₉₉ R R' S S' = cyclicShiftThetaHLD₁₄₃ R R' S S' := by
  unfold cyclicShiftThetaHLF₉₉ cyclicShiftThetaHLD₁₄₃
  rw [thetaHLSeg₁₃₇_eq_HLF₁₀₀_d]

/-- `HLD₁₄₂` with `HLF₉₉` replaced by `HLD₁₄₃`. -/
def cyclicShiftThetaHLD₁₄₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₄₃ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₂_eq_HLD₁₄₄ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₂ R R' S S' = cyclicShiftThetaHLD₁₄₄ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₂ cyclicShiftThetaHLD₁₄₄
  rw [thetaHLF₉₉_eq_HLD₁₄₃]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₃₉ (R R' S S' : B) :
    𝟙 (S ⊗ (S' ⊗ (R' ⊗ R))) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftEquivCounit S (assocCounit S' R' R)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) ((𝟙 S ⊗ₘ assoc S' R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R))) ≪⊗≫
    Iso.refl _

/-- `HLPair₄₈Y` cut into segments. -/
def cyclicShiftThetaHLL₂₄₆ (R R' S S' : B) :
    𝟙 (S ⊗ (S' ⊗ (R' ⊗ R))) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₃₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (pentagonator S S' R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLPair₄₈Y_eq_HLL₂₄₆ (R R' S S' : B) : cyclicShiftThetaHLPair₄₈Y R R' S S' = cyclicShiftThetaHLL₂₄₆ R R' S S' := by
  unfold cyclicShiftThetaHLPair₄₈Y cyclicShiftThetaHLL₂₄₆ cyclicShiftThetaHLSeg₁₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLPair₄₈Y_eq_HLL₂₄₆_cut (R R' S S' : B) : cyclicShiftThetaHLPair₄₈Y R R' S S' = cyclicShiftThetaHLL₂₄₆ R R' S S' := by
  rw [thetaHLPair₄₈Y_eq_HLL₂₄₆]

/-- `HLF₁₀₀` with `HLPair₄₈Y` cut into segments. -/
def cyclicShiftThetaHLL₂₄₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLL₂₄₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (assocUnit (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₀_eq_HLL₂₄₇ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₀ R R' S S' = cyclicShiftThetaHLL₂₄₇ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₀ cyclicShiftThetaHLL₂₄₇
  rw [thetaHLPair₄₈Y_eq_HLL₂₄₆_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₅₀ (R R' S S' : B) := whiskerLeftIso _ (pentagonator S S' R' R) ≪≫ whiskerRightIso (assocUnit (S ⊗ S') R' R) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₅₀x (R R' S S' : B) := whiskerRightIso (assocUnit (S ⊗ S') R' R) _ ≪≫ whiskerLeftIso _ (pentagonator S S' R' R)

theorem thetaHLPair₅₀_eq (R R' S S' : B) : cyclicShiftThetaHLPair₅₀ R R' S S' = cyclicShiftThetaHLPair₅₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FN#2 and SL-R, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₁g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftThetaHLPair₅₀ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₄₇_eq_HLF₁₀₁g (R R' S S' : B) : cyclicShiftThetaHLL₂₄₇ R R' S S' = cyclicShiftThetaHLF₁₀₁g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₄₇ cyclicShiftThetaHLF₁₀₁g cyclicShiftThetaHLL₂₄₆ cyclicShiftThetaHLPair₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 26. -/
def cyclicShiftThetaHLF₁₀₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftThetaHLPair₅₀x R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₃₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₁g_eq_HLF₁₀₁ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₁g R R' S S' = cyclicShiftThetaHLF₁₀₁ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₁g cyclicShiftThetaHLF₁₀₁
  rw [thetaHLPair₅₀_eq]

theorem thetaHLF₁₀₀_eq_HLF₁₀₁_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₀ R R' S S' = cyclicShiftThetaHLF₁₀₁ R R' S S' := by
  rw [thetaHLF₁₀₀_eq_HLL₂₄₇, thetaHLL₂₄₇_eq_HLF₁₀₁g, thetaHLF₁₀₁g_eq_HLF₁₀₁]

/-- `HLD₁₄₃` with `HLF₁₀₀` replaced by `HLF₁₀₁`. -/
def cyclicShiftThetaHLD₁₄₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₃_eq_HLD₁₄₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₃ R R' S S' = cyclicShiftThetaHLD₁₄₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₃ cyclicShiftThetaHLD₁₄₅
  rw [thetaHLF₁₀₀_eq_HLF₁₀₁_d]

/-- `HLD₁₄₄` with `HLD₁₄₃` replaced by `HLD₁₄₅`. -/
def cyclicShiftThetaHLD₁₄₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₄₅ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₄_eq_HLD₁₄₆ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₄ R R' S S' = cyclicShiftThetaHLD₁₄₆ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₄ cyclicShiftThetaHLD₁₄₆
  rw [thetaHLD₁₄₃_eq_HLD₁₄₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₄₀ (R R' S S' : B) :
    (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    (whiskerRightEquivUnit (assocUnit S S' R') R).symm ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₃₈` cut into segments. -/
def cyclicShiftThetaHLL₂₄₈ (R R' S S' : B) :
    assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHLSeg₁₄₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₃₈_eq_HLL₂₄₈ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₈ R R' S S' = cyclicShiftThetaHLL₂₄₈ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₃₈ cyclicShiftThetaHLL₂₄₈ cyclicShiftThetaHLSeg₁₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₃₈_eq_HLL₂₄₈_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₈ R R' S S' = cyclicShiftThetaHLL₂₄₈ R R' S S' := by
  rw [thetaHLSeg₁₃₈_eq_HLL₂₄₈]

/-- `HLF₁₀₁` with `HLSeg₁₃₈` cut into segments. -/
def cyclicShiftThetaHLL₂₄₉ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftThetaHLPair₅₀x R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLL₂₄₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₁_eq_HLL₂₄₉ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₁ R R' S S' = cyclicShiftThetaHLL₂₄₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₁ cyclicShiftThetaHLL₂₄₉
  rw [thetaHLSeg₁₃₈_eq_HLL₂₄₈_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₄₃ (R R' S S' : B) := (pentagonator S S' R' R) ≪≫ ((pentagonator S S' R' R).symm)

theorem thetaHLPairC₄₃_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₄₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₂g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S ⊗ S') R' R) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHLPairC₄₃ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₄₉_eq_HLF₁₀₂g (R R' S S' : B) : cyclicShiftThetaHLL₂₄₉ R R' S S' = cyclicShiftThetaHLF₁₀₂g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₄₉ cyclicShiftThetaHLF₁₀₂g cyclicShiftThetaHLPair₅₀x cyclicShiftThetaHLL₂₄₈ cyclicShiftThetaHLPairC₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 26. -/
def cyclicShiftThetaHLF₁₀₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S ⊗ S') R' R) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (Iso.refl ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R))) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₂g_eq_HLF₁₀₂ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₂g R R' S S' = cyclicShiftThetaHLF₁₀₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₂g cyclicShiftThetaHLF₁₀₂
  rw [thetaHLPairC₄₃_eq]

theorem thetaHLF₁₀₁_eq_HLF₁₀₂_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₁ R R' S S' = cyclicShiftThetaHLF₁₀₂ R R' S S' := by
  rw [thetaHLF₁₀₁_eq_HLL₂₄₉, thetaHLL₂₄₉_eq_HLF₁₀₂g, thetaHLF₁₀₂g_eq_HLF₁₀₂]

/-- `HLD₁₄₅` with `HLF₁₀₁` replaced by `HLF₁₀₂`. -/
def cyclicShiftThetaHLD₁₄₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₅_eq_HLD₁₄₇ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₅ R R' S S' = cyclicShiftThetaHLD₁₄₇ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₅ cyclicShiftThetaHLD₁₄₇
  rw [thetaHLF₁₀₁_eq_HLF₁₀₂_d]

/-- `HLD₁₄₆` with `HLD₁₄₅` replaced by `HLD₁₄₇`. -/
def cyclicShiftThetaHLD₁₄₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₄₇ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₆_eq_HLD₁₄₈ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₆ R R' S S' = cyclicShiftThetaHLD₁₄₈ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₆ cyclicShiftThetaHLD₁₄₈
  rw [thetaHLD₁₄₅_eq_HLD₁₄₇]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₅₁ (R R' S S' : B) := whiskerRightIso (assocUnit (S ⊗ S') R' R) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLSeg₁₄₀ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₅₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪≫ whiskerRightIso (assocUnit (S ⊗ S') R' R) _

theorem thetaHLPair₅₁_eq (R R' S S' : B) : cyclicShiftThetaHLPair₅₁ R R' S S' = cyclicShiftThetaHLPair₅₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FN#2 and SL-R, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₃g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLPair₅₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₀₂_eq_HLF₁₀₃g (R R' S S' : B) : cyclicShiftThetaHLF₁₀₂ R R' S S' = cyclicShiftThetaHLF₁₀₃g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₂ cyclicShiftThetaHLF₁₀₃g cyclicShiftThetaHLPair₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 27. -/
def cyclicShiftThetaHLF₁₀₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLPair₅₁x R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₃g_eq_HLF₁₀₃ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₃g R R' S S' = cyclicShiftThetaHLF₁₀₃ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₃g cyclicShiftThetaHLF₁₀₃
  rw [thetaHLPair₅₁_eq]

theorem thetaHLF₁₀₂_eq_HLF₁₀₃_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₂ R R' S S' = cyclicShiftThetaHLF₁₀₃ R R' S S' := by
  rw [thetaHLF₁₀₂_eq_HLF₁₀₃g, thetaHLF₁₀₃g_eq_HLF₁₀₃]

/-- `HLD₁₄₇` with `HLF₁₀₂` replaced by `HLF₁₀₃`. -/
def cyclicShiftThetaHLD₁₄₉ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₇_eq_HLD₁₄₉ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₇ R R' S S' = cyclicShiftThetaHLD₁₄₉ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₇ cyclicShiftThetaHLD₁₄₉
  rw [thetaHLF₁₀₂_eq_HLF₁₀₃_d]

/-- `HLD₁₄₈` with `HLD₁₄₇` replaced by `HLD₁₄₉`. -/
def cyclicShiftThetaHLD₁₅₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₄₉ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₈_eq_HLD₁₅₀ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₈ R R' S S' = cyclicShiftThetaHLD₁₅₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₈ cyclicShiftThetaHLD₁₅₀
  rw [thetaHLD₁₄₇_eq_HLD₁₄₉]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₄₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLF₁₀₃` cut into segments. -/
def cyclicShiftThetaHLL₂₅₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₄₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ S') R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₀₃_eq_HLL₂₅₀ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₃ R R' S S' = cyclicShiftThetaHLL₂₅₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₃ cyclicShiftThetaHLL₂₅₀ cyclicShiftThetaHLPair₅₁x cyclicShiftThetaHLSeg₁₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLF₁₀₃_eq_HLL₂₅₀_cut (R R' S S' : B) : cyclicShiftThetaHLF₁₀₃ R R' S S' = cyclicShiftThetaHLL₂₅₀ R R' S S' := by
  rw [thetaHLF₁₀₃_eq_HLL₂₅₀]

/-- `HLD₁₄₉` with `HLF₁₀₃` cut into segments. -/
def cyclicShiftThetaHLL₂₅₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLL₂₅₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S ⊗ S') R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ S') R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₄₉_eq_HLL₂₅₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₄₉ R R' S S' = cyclicShiftThetaHLL₂₅₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₄₉ cyclicShiftThetaHLL₂₅₁
  rw [thetaHLF₁₀₃_eq_HLL₂₅₀_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₄₄ (R R' S S' : B) := (assocUnit (S ⊗ S') R' R) ≪≫ ((assocUnit (S ⊗ S') R' R).symm)

theorem thetaHLPairC₄₄_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₄₄ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₄g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₄₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLPairC₄₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₅₁_eq_HLF₁₀₄g (R R' S S' : B) : cyclicShiftThetaHLL₂₅₁ R R' S S' = cyclicShiftThetaHLF₁₀₄g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₅₁ cyclicShiftThetaHLF₁₀₄g cyclicShiftThetaHLL₂₅₀ cyclicShiftThetaHLPairC₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 27. -/
def cyclicShiftThetaHLF₁₀₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₁₄₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₄g_eq_HLF₁₀₄ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₄g R R' S S' = cyclicShiftThetaHLF₁₀₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₄g cyclicShiftThetaHLF₁₀₄
  rw [thetaHLPairC₄₄_eq]

theorem thetaHLD₁₄₉_eq_HLF₁₀₄_d (R R' S S' : B) : cyclicShiftThetaHLD₁₄₉ R R' S S' = cyclicShiftThetaHLF₁₀₄ R R' S S' := by
  rw [thetaHLD₁₄₉_eq_HLL₂₅₁, thetaHLL₂₅₁_eq_HLF₁₀₄g, thetaHLF₁₀₄g_eq_HLF₁₀₄]

/-- `HLD₁₅₀` with `HLD₁₄₉` replaced by `HLF₁₀₄`. -/
def cyclicShiftThetaHLD₁₅₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLF₁₀₄ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₀_eq_HLD₁₅₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₀ R R' S S' = cyclicShiftThetaHLD₁₅₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₀ cyclicShiftThetaHLD₁₅₁
  rw [thetaHLD₁₄₉_eq_HLF₁₀₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₄₂ (R R' S S' : B) :
    𝟙 (S ⊗ ((S' ⊗ R') ⊗ R)) ≅
      assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    (assocCounit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerLeftIso (assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) (assoc S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₃₉` cut into segments. -/
def cyclicShiftThetaHLL₂₅₂ (R R' S S' : B) :
    𝟙 (S ⊗ (S' ⊗ (R' ⊗ R))) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftEquivCounit S (assocCounit S' R' R)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₃₉_eq_HLL₂₅₂ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₉ R R' S S' = cyclicShiftThetaHLL₂₅₂ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₃₉ cyclicShiftThetaHLL₂₅₂ cyclicShiftThetaHLSeg₁₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₃₉_eq_HLL₂₅₂_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₃₉ R R' S S' = cyclicShiftThetaHLL₂₅₂ R R' S S' := by
  rw [thetaHLSeg₁₃₉_eq_HLL₂₅₂]

/-- `HLSeg₁₄₁` with `HLSeg₁₃₉` cut into segments. -/
def cyclicShiftThetaHLL₂₅₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLL₂₅₂ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₁₄₁_eq_HLL₂₅₃ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₄₁ R R' S S' = cyclicShiftThetaHLL₂₅₃ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₄₁ cyclicShiftThetaHLL₂₅₃
  rw [thetaHLSeg₁₃₉_eq_HLL₂₅₂_cut]

/-- After FN#2 and SL-R, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₅g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit S' R' R)).symm) ((𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₅₃_eq_HLF₁₀₅g (R R' S S' : B) : cyclicShiftThetaHLL₂₅₃ R R' S S' = cyclicShiftThetaHLF₁₀₅g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₅₃ cyclicShiftThetaHLF₁₀₅g cyclicShiftThetaHLL₂₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 28. -/
def cyclicShiftThetaHLF₁₀₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (λ_ ((𝟙 S ⊗ₘ assocInv S' R' R)) ≪≫ (ρ_ ((𝟙 S ⊗ₘ assocInv S' R' R))).symm ≪≫ whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerLeftEquivUnit S (assocUnit S' R' R)) ≪≫ (α_ ((𝟙 S ⊗ₘ assocInv S' R' R)) ((𝟙 S ⊗ₘ assoc S' R' R)) ((𝟙 S ⊗ₘ assocInv S' R' R))).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₅g_eq_HLF₁₀₅ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₅g R R' S S' = cyclicShiftThetaHLF₁₀₅ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₅g cyclicShiftThetaHLF₁₀₅
  rw [show whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit S' R' R)).symm) ((𝟙 S ⊗ₘ assocInv S' R' R)) = λ_ ((𝟙 S ⊗ₘ assocInv S' R' R)) ≪≫ (ρ_ ((𝟙 S ⊗ₘ assocInv S' R' R))).symm ≪≫ whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerLeftEquivUnit S (assocUnit S' R' R)) ≪≫ (α_ ((𝟙 S ⊗ₘ assocInv S' R' R)) ((𝟙 S ⊗ₘ assoc S' R' R)) ((𝟙 S ⊗ₘ assocInv S' R' R))).symm from whiskerRightIso_unit_eq_of_triangle ((whiskerLeftEquivCounit S (assocCounit S' R' R)).symm) ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left S S' R' R)]

theorem thetaHLSeg₁₄₁_eq_HLF₁₀₅_d (R R' S S' : B) : cyclicShiftThetaHLSeg₁₄₁ R R' S S' = cyclicShiftThetaHLF₁₀₅ R R' S S' := by
  rw [thetaHLSeg₁₄₁_eq_HLL₂₅₃, thetaHLL₂₅₃_eq_HLF₁₀₅g, thetaHLF₁₀₅g_eq_HLF₁₀₅]

/-- `HLF₁₀₄` with `HLSeg₁₄₁` replaced by `HLF₁₀₅`. -/
def cyclicShiftThetaHLD₁₅₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₄_eq_HLD₁₅₂ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₄ R R' S S' = cyclicShiftThetaHLD₁₅₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₄ cyclicShiftThetaHLD₁₅₂
  rw [thetaHLSeg₁₄₁_eq_HLF₁₀₅_d]

/-- `HLD₁₅₁` with `HLF₁₀₄` replaced by `HLD₁₅₂`. -/
def cyclicShiftThetaHLD₁₅₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₅₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₁_eq_HLD₁₅₃ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₁ R R' S S' = cyclicShiftThetaHLD₁₅₃ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₁ cyclicShiftThetaHLD₁₅₃
  rw [thetaHLF₁₀₄_eq_HLD₁₅₂]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₅₂ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftEquivUnit S (assocUnit S' R' R)) ≪≫ whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₅₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftEquivUnit S (assocUnit S' R' R))

theorem thetaHLPair₅₂_eq (R R' S S' : B) : cyclicShiftThetaHLPair₅₂ R R' S S' = cyclicShiftThetaHLPair₅₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FN#2 and SL-R, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₆g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLPair₅₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₀₅_eq_HLF₁₀₆g (R R' S S' : B) : cyclicShiftThetaHLF₁₀₅ R R' S S' = cyclicShiftThetaHLF₁₀₆g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₅ cyclicShiftThetaHLF₁₀₆g cyclicShiftThetaHLPair₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 28. -/
def cyclicShiftThetaHLF₁₀₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLPair₅₂x R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₆g_eq_HLF₁₀₆ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₆g R R' S S' = cyclicShiftThetaHLF₁₀₆ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₆g cyclicShiftThetaHLF₁₀₆
  rw [thetaHLPair₅₂_eq]

theorem thetaHLF₁₀₅_eq_HLF₁₀₆_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₅ R R' S S' = cyclicShiftThetaHLF₁₀₆ R R' S S' := by
  rw [thetaHLF₁₀₅_eq_HLF₁₀₆g, thetaHLF₁₀₆g_eq_HLF₁₀₆]

/-- `HLD₁₅₂` with `HLF₁₀₅` replaced by `HLF₁₀₆`. -/
def cyclicShiftThetaHLD₁₅₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₂_eq_HLD₁₅₄ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₂ R R' S S' = cyclicShiftThetaHLD₁₅₄ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₂ cyclicShiftThetaHLD₁₅₄
  rw [thetaHLF₁₀₅_eq_HLF₁₀₆_d]

/-- `HLD₁₅₃` with `HLD₁₅₂` replaced by `HLD₁₅₄`. -/
def cyclicShiftThetaHLD₁₅₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₅₄ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₃_eq_HLD₁₅₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₃ R R' S S' = cyclicShiftThetaHLD₁₅₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₃ cyclicShiftThetaHLD₁₅₅
  rw [thetaHLD₁₅₂_eq_HLD₁₅₄]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₄₃ (R R' S S' : B) :
    (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    (whiskerRightEquivUnit (assocUnit S S' R') R).symm ≪⊗≫
    Iso.refl _

/-- `HLSeg₁₄₀` cut into segments. -/
def cyclicShiftThetaHLL₂₅₄ (R R' S S' : B) :
    (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHLSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₁₄₀_eq_HLL₂₅₄ (R R' S S' : B) : cyclicShiftThetaHLSeg₁₄₀ R R' S S' = cyclicShiftThetaHLL₂₅₄ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₁₄₀ cyclicShiftThetaHLL₂₅₄ cyclicShiftThetaHLSeg₁₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₁₄₀_eq_HLL₂₅₄_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₁₄₀ R R' S S' = cyclicShiftThetaHLL₂₅₄ R R' S S' := by
  rw [thetaHLSeg₁₄₀_eq_HLL₂₅₄]

/-- `HLF₁₀₆` with `HLSeg₁₄₀` cut into segments. -/
def cyclicShiftThetaHLL₂₅₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLPair₅₂x R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLL₂₅₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₆_eq_HLL₂₅₅ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₆ R R' S S' = cyclicShiftThetaHLL₂₅₅ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₆ cyclicShiftThetaHLL₂₅₅
  rw [thetaHLSeg₁₄₀_eq_HLL₂₅₄_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₄₅ (R R' S S' : B) := (whiskerLeftEquivUnit S (assocUnit S' R' R)) ≪≫ ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm)

theorem thetaHLPairC₄₅_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₄₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₇g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHLPairC₄₅ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₂₅₅_eq_HLF₁₀₇g (R R' S S' : B) : cyclicShiftThetaHLL₂₅₅ R R' S S' = cyclicShiftThetaHLF₁₀₇g R R' S S' := by
  unfold cyclicShiftThetaHLL₂₅₅ cyclicShiftThetaHLF₁₀₇g cyclicShiftThetaHLPair₅₂x cyclicShiftThetaHLL₂₅₄ cyclicShiftThetaHLPairC₄₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 28. -/
def cyclicShiftThetaHLF₁₀₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHLSeg₁₄₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₇g_eq_HLF₁₀₇ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₇g R R' S S' = cyclicShiftThetaHLF₁₀₇ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₇g cyclicShiftThetaHLF₁₀₇
  rw [thetaHLPairC₄₅_eq]

theorem thetaHLF₁₀₆_eq_HLF₁₀₇_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₆ R R' S S' = cyclicShiftThetaHLF₁₀₇ R R' S S' := by
  rw [thetaHLF₁₀₆_eq_HLL₂₅₅, thetaHLL₂₅₅_eq_HLF₁₀₇g, thetaHLF₁₀₇g_eq_HLF₁₀₇]

/-- `HLD₁₅₄` with `HLF₁₀₆` replaced by `HLF₁₀₇`. -/
def cyclicShiftThetaHLD₁₅₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₄_eq_HLD₁₅₆ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₄ R R' S S' = cyclicShiftThetaHLD₁₅₆ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₄ cyclicShiftThetaHLD₁₅₆
  rw [thetaHLF₁₀₆_eq_HLF₁₀₇_d]

/-- `HLD₁₅₅` with `HLD₁₅₄` replaced by `HLD₁₅₆`. -/
def cyclicShiftThetaHLD₁₅₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₅₆ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₅_eq_HLD₁₅₇ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₅ R R' S S' = cyclicShiftThetaHLD₁₅₇ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₅ cyclicShiftThetaHLD₁₅₇
  rw [thetaHLD₁₅₄_eq_HLD₁₅₆]

/-- After FN#2 and SL-R, reduction step 29 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₈g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) (assocInv S (S' ⊗ R') R)) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) (assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₀₇_eq_HLF₁₀₈g (R R' S S' : B) : cyclicShiftThetaHLF₁₀₇ R R' S S' = cyclicShiftThetaHLF₁₀₈g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₇ cyclicShiftThetaHLF₁₀₈g cyclicShiftThetaHLSeg₁₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
