import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27o

/-!
# Region 6f, Θ-half, Stage 3, part 27 — the head against r3–r6: `thetaHead_eq_reduce₀` — part 16 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H5–H8). `cyclicShiftThetaHeadE₁` (Region6fT26p: the head behind r1, r2 followed by Ω, in elementary cells) is compared with the steps r3–r6 of the canonical reduction: the chain `cyclicShiftThetaHL₀ = HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` on `Word₀₂` is reduced to the identity. Bricks: **KYB′#2** `braid_kill_through_yangBaxter_second_eq_tensorRight R S S' R'` (the head's Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'` with the kill of `ν_{S',S}` becomes r3's `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` with the kill in the slot `(− ⊗ R) ⊗ R'`; H5), **SL-R** `whiskerRightEquivCounit_nested_eq (syllepsis S' S) R R'` (that kill is the block kill in the slot `− ⊗ (R ⊗ R')`), **FN#2** `braid_kill_through_interchange_left_eq S' S R R'` (the head's far move `(braidInterchange S R S' R')⁻¹` with the block kill becomes r4's `braidInterchange S' R S R'` with the block kill in the slot `− ⊗ (R' ⊗ R)`; H7), **SL-R** at `(R', R)` on the inverse of r5's kill. Everything else — H6 (the far move past r3's Yang–Baxter) and H8 (Ω and the frames against r6: the pentagonators `R S' S R'`, `S' R S R'`, `S' S R R'`, and against r5, r4, r3: `S S' R' R`, `S S' R R'`, `S R S' R'`) — is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer. `cyclicShiftReduce₀Step6` ends at the def `cyclicShiftMinWord`; its copy `cyclicShiftThetaStep6E` has the seven letters in its type (`reduce₀Step6_eq_E`, by `rfl`). Result: **`thetaHead_eq_reduce₀`**. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h7.py`).

This module:
* reduction step 29: slide (assocCounit S (S' ⊗ R') R).symm after, then cancel; cancel assocUnit S (S' ⊗ R') R with step 2 (right, 1 runs)
* reduction step 30: slide (whiskerRightEquivCounit (assocCounit S S' R') R).symm after, then cancel; cancel whiskerRightEquivUnit (assocUnit S S' R') R with step 1 (right, 0 runs)
* **the chain is the identity** (`headL₀_eq_refl`); `headE₁_eq_steps : HeadE₁ = Step3 ≪≫ Step4 ≪≫ Step5 ≪≫ Step6`; **`thetaHead_eq_reduce₀ : cyclicShiftDressing₀ ≪≫ cyclicShiftMiddleHeadΘ₁₀ ≪≫ cyclicShiftThetaOmega = cyclicShiftReduce₀`** (Θ-head)
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- After FN#2 and SL-R, reduction step 29. -/
def cyclicShiftThetaHLF₁₀₈ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (λ_ (assocInv S (S' ⊗ R') R) ≪≫ (ρ_ (assocInv S (S' ⊗ R') R)).symm ≪≫ whiskerLeftIso (assocInv S (S' ⊗ R') R) (assocUnit S (S' ⊗ R') R) ≪≫ (α_ (assocInv S (S' ⊗ R') R) (assoc S (S' ⊗ R') R) (assocInv S (S' ⊗ R') R)).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) (assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₈g_eq_HLF₁₀₈ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₈g R R' S S' = cyclicShiftThetaHLF₁₀₈ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₈g cyclicShiftThetaHLF₁₀₈
  rw [show whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) (assocInv S (S' ⊗ R') R) = λ_ (assocInv S (S' ⊗ R') R) ≪≫ (ρ_ (assocInv S (S' ⊗ R') R)).symm ≪≫ whiskerLeftIso (assocInv S (S' ⊗ R') R) (assocUnit S (S' ⊗ R') R) ≪≫ (α_ (assocInv S (S' ⊗ R') R) (assoc S (S' ⊗ R') R) (assocInv S (S' ⊗ R') R)).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit S (S' ⊗ R') R).symm) ((assocUnit S (S' ⊗ R') R).symm) ((by have h := (assocInvAdj S (S' ⊗ R') R).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

theorem thetaHLF₁₀₇_eq_HLF₁₀₈_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₇ R R' S S' = cyclicShiftThetaHLF₁₀₈ R R' S S' := by
  rw [thetaHLF₁₀₇_eq_HLF₁₀₈g, thetaHLF₁₀₈g_eq_HLF₁₀₈]

/-- `HLD₁₅₆` with `HLF₁₀₇` replaced by `HLF₁₀₈`. -/
def cyclicShiftThetaHLD₁₅₈ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₆_eq_HLD₁₅₈ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₆ R R' S S' = cyclicShiftThetaHLD₁₅₈ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₆ cyclicShiftThetaHLD₁₅₈
  rw [thetaHLF₁₀₇_eq_HLF₁₀₈_d]

/-- `HLD₁₅₇` with `HLD₁₅₆` replaced by `HLD₁₅₈`. -/
def cyclicShiftThetaHLD₁₅₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₅₈ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₇_eq_HLD₁₅₉ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₇ R R' S S' = cyclicShiftThetaHLD₁₅₉ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₇ cyclicShiftThetaHLD₁₅₉
  rw [thetaHLD₁₅₆_eq_HLD₁₅₈]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₅₃ (R R' S S' : B) := whiskerLeftIso _ (assocUnit S (S' ⊗ R') R) ≪≫ whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₅₃x (R R' S S' : B) := whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) _ ≪≫ whiskerLeftIso _ (assocUnit S (S' ⊗ R') R)

theorem thetaHLPair₅₃_eq (R R' S S' : B) : cyclicShiftThetaHLPair₅₃ R R' S S' = cyclicShiftThetaHLPair₅₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FN#2 and SL-R, reduction step 29 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₀₉g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHLPair₅₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₀₈_eq_HLF₁₀₉g (R R' S S' : B) : cyclicShiftThetaHLF₁₀₈ R R' S S' = cyclicShiftThetaHLF₁₀₉g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₈ cyclicShiftThetaHLF₁₀₉g cyclicShiftThetaHLPair₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 29. -/
def cyclicShiftThetaHLF₁₀₉ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHLPair₅₃x R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLSeg₁₄₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₀₉g_eq_HLF₁₀₉ (R R' S S' : B) : cyclicShiftThetaHLF₁₀₉g R R' S S' = cyclicShiftThetaHLF₁₀₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₉g cyclicShiftThetaHLF₁₀₉
  rw [thetaHLPair₅₃_eq]

theorem thetaHLF₁₀₈_eq_HLF₁₀₉_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₈ R R' S S' = cyclicShiftThetaHLF₁₀₉ R R' S S' := by
  rw [thetaHLF₁₀₈_eq_HLF₁₀₉g, thetaHLF₁₀₉g_eq_HLF₁₀₉]

/-- `HLD₁₅₈` with `HLF₁₀₈` replaced by `HLF₁₀₉`. -/
def cyclicShiftThetaHLD₁₆₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₀₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₈_eq_HLD₁₆₀ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₈ R R' S S' = cyclicShiftThetaHLD₁₆₀ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₈ cyclicShiftThetaHLD₁₆₀
  rw [thetaHLF₁₀₈_eq_HLF₁₀₉_d]

/-- `HLD₁₅₉` with `HLD₁₅₈` replaced by `HLD₁₆₀`. -/
def cyclicShiftThetaHLD₁₆₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₆₀ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₅₉_eq_HLD₁₆₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₅₉ R R' S S' = cyclicShiftThetaHLD₁₆₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₅₉ cyclicShiftThetaHLD₁₆₁
  rw [thetaHLD₁₅₈_eq_HLD₁₆₀]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₄₆ (R R' S S' : B) := (assocUnit S (S' ⊗ R') R) ≪≫ ((assocUnit S (S' ⊗ R') R).symm)

theorem thetaHLPairC₄₆_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₄₆ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 29 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₁₀g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftThetaHLPairC₄₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₀₉_eq_HLF₁₁₀g (R R' S S' : B) : cyclicShiftThetaHLF₁₀₉ R R' S S' = cyclicShiftThetaHLF₁₁₀g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₀₉ cyclicShiftThetaHLF₁₁₀g cyclicShiftThetaHLPair₅₃x cyclicShiftThetaHLSeg₁₄₃ cyclicShiftThetaHLPairC₄₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 29. -/
def cyclicShiftThetaHLF₁₁₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₁₀g_eq_HLF₁₁₀ (R R' S S' : B) : cyclicShiftThetaHLF₁₁₀g R R' S S' = cyclicShiftThetaHLF₁₁₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₁₀g cyclicShiftThetaHLF₁₁₀
  rw [thetaHLPairC₄₆_eq]

theorem thetaHLF₁₀₉_eq_HLF₁₁₀_d (R R' S S' : B) : cyclicShiftThetaHLF₁₀₉ R R' S S' = cyclicShiftThetaHLF₁₁₀ R R' S S' := by
  rw [thetaHLF₁₀₉_eq_HLF₁₁₀g, thetaHLF₁₁₀g_eq_HLF₁₁₀]

/-- `HLD₁₆₀` with `HLF₁₀₉` replaced by `HLF₁₁₀`. -/
def cyclicShiftThetaHLD₁₆₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₆₀_eq_HLD₁₆₂ (R R' S S' : B) : cyclicShiftThetaHLD₁₆₀ R R' S S' = cyclicShiftThetaHLD₁₆₂ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₆₀ cyclicShiftThetaHLD₁₆₂
  rw [thetaHLF₁₀₉_eq_HLF₁₁₀_d]

/-- `HLD₁₆₁` with `HLD₁₆₀` replaced by `HLD₁₆₂`. -/
def cyclicShiftThetaHLD₁₆₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₆₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₆₁_eq_HLD₁₆₃ (R R' S S' : B) : cyclicShiftThetaHLD₁₆₁ R R' S S' = cyclicShiftThetaHLD₁₆₃ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₆₁ cyclicShiftThetaHLD₁₆₃
  rw [thetaHLD₁₆₀_eq_HLD₁₆₂]

/-- After FN#2 and SL-R, reduction step 30 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₁₁g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₁₀_eq_HLF₁₁₁g (R R' S S' : B) : cyclicShiftThetaHLF₁₁₀ R R' S S' = cyclicShiftThetaHLF₁₁₁g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₁₀ cyclicShiftThetaHLF₁₁₁g
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 30. -/
def cyclicShiftThetaHLF₁₁₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (λ_ ((assocInv S S' R' ⊗ₘ 𝟙 R)) ≪≫ (ρ_ ((assocInv S S' R' ⊗ₘ 𝟙 R))).symm ≪≫ whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S S' R') R) ≪≫ (α_ ((assocInv S S' R' ⊗ₘ 𝟙 R)) ((assoc S S' R' ⊗ₘ 𝟙 R)) ((assocInv S S' R' ⊗ₘ 𝟙 R))).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₁₁g_eq_HLF₁₁₁ (R R' S S' : B) : cyclicShiftThetaHLF₁₁₁g R R' S S' = cyclicShiftThetaHLF₁₁₁ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₁₁g cyclicShiftThetaHLF₁₁₁
  rw [show whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R)) = λ_ ((assocInv S S' R' ⊗ₘ 𝟙 R)) ≪≫ (ρ_ ((assocInv S S' R' ⊗ₘ 𝟙 R))).symm ≪≫ whiskerLeftIso ((assocInv S S' R' ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S S' R') R) ≪≫ (α_ ((assocInv S S' R' ⊗ₘ 𝟙 R)) ((assoc S S' R' ⊗ₘ 𝟙 R)) ((assocInv S S' R' ⊗ₘ 𝟙 R))).symm from whiskerRightIso_unit_eq_of_triangle ((whiskerRightEquivCounit (assocCounit S S' R') R).symm) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (whiskerRightEquiv_assocCounit_inv_assocUnit_inv_left S S' R' R)]

theorem thetaHLF₁₁₀_eq_HLF₁₁₁_d (R R' S S' : B) : cyclicShiftThetaHLF₁₁₀ R R' S S' = cyclicShiftThetaHLF₁₁₁ R R' S S' := by
  rw [thetaHLF₁₁₀_eq_HLF₁₁₁g, thetaHLF₁₁₁g_eq_HLF₁₁₁]

/-- `HLD₁₆₂` with `HLF₁₁₀` replaced by `HLF₁₁₁`. -/
def cyclicShiftThetaHLD₁₆₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₆₂_eq_HLD₁₆₄ (R R' S S' : B) : cyclicShiftThetaHLD₁₆₂ R R' S S' = cyclicShiftThetaHLD₁₆₄ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₆₂ cyclicShiftThetaHLD₁₆₄
  rw [thetaHLF₁₁₀_eq_HLF₁₁₁_d]

/-- `HLD₁₆₃` with `HLD₁₆₂` replaced by `HLD₁₆₄`. -/
def cyclicShiftThetaHLD₁₆₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₆₄ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₆₃_eq_HLD₁₆₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₆₃ R R' S S' = cyclicShiftThetaHLD₁₆₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₆₃ cyclicShiftThetaHLD₁₆₅
  rw [thetaHLD₁₆₂_eq_HLD₁₆₄]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₄₇ (R R' S S' : B) := (whiskerRightEquivUnit (assocUnit S S' R') R) ≪≫ ((whiskerRightEquivUnit (assocUnit S S' R') R).symm)

theorem thetaHLPairC₄₇_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₄₇ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After FN#2 and SL-R, reduction step 30 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₁₁₂g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHLPairC₄₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₁₁₁_eq_HLF₁₁₂g (R R' S S' : B) : cyclicShiftThetaHLF₁₁₁ R R' S S' = cyclicShiftThetaHLF₁₁₂g R R' S S' := by
  unfold cyclicShiftThetaHLF₁₁₁ cyclicShiftThetaHLF₁₁₂g cyclicShiftThetaHLPairC₄₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 30. -/
def cyclicShiftThetaHLF₁₁₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLF₁₁₂g_eq_HLF₁₁₂ (R R' S S' : B) : cyclicShiftThetaHLF₁₁₂g R R' S S' = cyclicShiftThetaHLF₁₁₂ R R' S S' := by
  unfold cyclicShiftThetaHLF₁₁₂g cyclicShiftThetaHLF₁₁₂
  rw [thetaHLPairC₄₇_eq]

theorem thetaHLF₁₁₁_eq_HLF₁₁₂_d (R R' S S' : B) : cyclicShiftThetaHLF₁₁₁ R R' S S' = cyclicShiftThetaHLF₁₁₂ R R' S S' := by
  rw [thetaHLF₁₁₁_eq_HLF₁₁₂g, thetaHLF₁₁₂g_eq_HLF₁₁₂]

/-- `HLD₁₆₄` with `HLF₁₁₁` replaced by `HLF₁₁₂`. -/
def cyclicShiftThetaHLD₁₆₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLF₁₁₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₆₄_eq_HLD₁₆₆ (R R' S S' : B) : cyclicShiftThetaHLD₁₆₄ R R' S S' = cyclicShiftThetaHLD₁₆₆ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₆₄ cyclicShiftThetaHLD₁₆₆
  rw [thetaHLF₁₁₁_eq_HLF₁₁₂_d]

/-- `HLD₁₆₅` with `HLD₁₆₄` replaced by `HLD₁₆₆`. -/
def cyclicShiftThetaHLD₁₆₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHLD₁₆₆ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R'))) ((𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₆₅_eq_HLD₁₆₇ (R R' S S' : B) : cyclicShiftThetaHLD₁₆₅ R R' S S' = cyclicShiftThetaHLD₁₆₇ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₆₅ cyclicShiftThetaHLD₁₆₇
  rw [thetaHLD₁₆₄_eq_HLD₁₆₆]

theorem headL₀_eq_last (R R' S S' : B) : cyclicShiftThetaHL₀ R R' S S' = cyclicShiftThetaHLD₁₆₇ R R' S S' := by
  rw [thetaHL₀_eq_HLL₁_cut, thetaHLL₁_eq_HLD₁, thetaHLD₁_eq_HLL₃, thetaHLL₃_eq_HLB₁g, thetaHLB₁g_eq_HLB₁, thetaHLB₁_eq_HLB₂g, thetaHLB₂g_eq_HLB₂, thetaHLB₂_eq_HLL₄_cut, thetaHLL₄_eq_HLD₂, thetaHLD₂_eq_HLL₁₂, thetaHLL₁₂_eq_HLL₁₄, thetaHLL₁₄_eq_HLF₃g, thetaHLF₃g_eq_HLF₃, thetaHLF₃_eq_HLL₂₂, thetaHLL₂₂_eq_HLL₂₄, thetaHLL₂₄_eq_HLF₄g, thetaHLF₄g_eq_HLF₄, thetaHLF₄_eq_HLF₅g, thetaHLF₅g_eq_HLF₅, thetaHLF₅_eq_HLD₃, thetaHLD₃_eq_HLD₄, thetaHLD₄_eq_HLD₇, thetaHLD₇_eq_HLD₁₀, thetaHLD₁₀_eq_HLD₁₃, thetaHLD₁₃_eq_HLD₁₆, thetaHLD₁₆_eq_HLD₂₀, thetaHLD₂₀_eq_HLD₂₃, thetaHLD₂₃_eq_HLD₂₇, thetaHLD₂₇_eq_HLD₃₀, thetaHLD₃₀_eq_HLD₃₄, thetaHLD₃₄_eq_HLD₃₇, thetaHLD₃₇_eq_HLD₄₁, thetaHLD₄₁_eq_HLD₄₄, thetaHLD₄₄_eq_HLD₄₈, thetaHLD₄₈_eq_HLD₅₂, thetaHLD₅₂_eq_HLD₅₃, thetaHLD₅₃_eq_HLD₅₅, thetaHLD₅₅_eq_HLD₅₆, thetaHLD₅₆_eq_HLD₆₀, thetaHLD₆₀_eq_HLD₆₄, thetaHLD₆₄_eq_HLD₆₈, thetaHLD₆₈_eq_HLD₇₀, thetaHLD₇₀_eq_HLD₇₂, thetaHLD₇₂_eq_HLD₇₄, thetaHLD₇₄_eq_HLD₇₆, thetaHLD₇₆_eq_HLD₇₈, thetaHLD₇₈_eq_HLD₈₀, thetaHLD₈₀_eq_HLD₈₂, thetaHLD₈₂_eq_HLD₈₅, thetaHLD₈₅_eq_HLD₈₈, thetaHLD₈₈_eq_HLD₉₀, thetaHLD₉₀_eq_HLD₉₂, thetaHLD₉₂_eq_HLD₉₄, thetaHLD₉₄_eq_HLD₉₆, thetaHLD₉₆_eq_HLD₉₈, thetaHLD₉₈_eq_HLD₁₀₀, thetaHLD₁₀₀_eq_HLD₁₀₂, thetaHLD₁₀₂_eq_HLD₁₀₄, thetaHLD₁₀₄_eq_HLD₁₀₆, thetaHLD₁₀₆_eq_HLD₁₀₈, thetaHLD₁₀₈_eq_HLD₁₁₁, thetaHLD₁₁₁_eq_HLL₁₅₀, thetaHLL₁₅₀_eq_HLF₄₇g, thetaHLF₄₇g_eq_HLF₄₇, thetaHLF₄₇_eq_HLL₁₅₂, thetaHLL₁₅₂_eq_HLB₃g, thetaHLB₃g_eq_HLB₃, thetaHLB₃_eq_HLB₄g, thetaHLB₄g_eq_HLB₄, thetaHLB₄_eq_HLD₁₁₄, thetaHLD₁₁₄_eq_HLL₁₅₄_cut, thetaHLL₁₅₄_eq_HLN₃g, thetaHLN₃g_eq_HLN₃, thetaHLN₃_eq_HLD₁₁₇, thetaHLD₁₁₇_eq_HLD₁₁₉, thetaHLD₁₁₉_eq_HLD₁₂₁, thetaHLD₁₂₁_eq_HLD₁₂₃, thetaHLD₁₂₃_eq_HLD₁₂₅, thetaHLD₁₂₅_eq_HLD₁₂₇, thetaHLD₁₂₇_eq_HLL₁₆₀, thetaHLL₁₆₀_eq_HLF₅₄g, thetaHLF₅₄g_eq_HLF₅₄, thetaHLF₅₄_eq_HLF₅₅g, thetaHLF₅₅g_eq_HLF₅₅, thetaHLF₅₅_eq_HLL₁₆₁_cut, thetaHLL₁₆₁_eq_HLD₁₂₈, thetaHLD₁₂₈_eq_HLL₁₆₅, thetaHLL₁₆₅_eq_HLL₁₆₇, thetaHLL₁₆₇_eq_HLF₅₇g, thetaHLF₅₇g_eq_HLF₅₇, thetaHLF₅₇_eq_HLD₁₂₉, thetaHLD₁₂₉_eq_HLL₁₇₁, thetaHLL₁₇₁_eq_HLF₅₉g, thetaHLF₅₉g_eq_HLF₅₉, thetaHLF₅₉_eq_HLF₆₀g, thetaHLF₆₀g_eq_HLF₆₀, thetaHLF₆₀_eq_HLL₁₇₉, thetaHLL₁₇₉_eq_HLF₆₁g, thetaHLF₆₁g_eq_HLF₆₁, thetaHLF₆₁_eq_HLL₁₈₀_cut, thetaHLL₁₈₀_eq_HLD₁₃₀, thetaHLD₁₃₀_eq_HLL₁₈₂, thetaHLL₁₈₂_eq_HLF₆₃g, thetaHLF₆₃g_eq_HLF₆₃, thetaHLF₆₃_eq_HLF₆₄g, thetaHLF₆₄g_eq_HLF₆₄, thetaHLF₆₄_eq_HLL₁₈₄, thetaHLL₁₈₄_eq_HLL₁₈₆, thetaHLL₁₈₆_eq_HLF₆₅g, thetaHLF₆₅g_eq_HLF₆₅, thetaHLF₆₅_eq_HLD₁₃₁, thetaHLD₁₃₁_eq_HLL₁₉₀, thetaHLL₁₉₀_eq_HLF₆₇g, thetaHLF₆₇g_eq_HLF₆₇, thetaHLF₆₇_eq_HLD₁₃₂, thetaHLD₁₃₂_eq_HLL₁₉₂, thetaHLL₁₉₂_eq_HLF₆₉g, thetaHLF₆₉g_eq_HLF₆₉, thetaHLF₆₉_eq_HLD₁₃₃, thetaHLD₁₃₃_eq_HLF₇₁g, thetaHLF₇₁g_eq_HLF₇₁, thetaHLF₇₁_eq_HLL₁₉₄, thetaHLL₁₉₄_eq_HLF₇₂g, thetaHLF₇₂g_eq_HLF₇₂, thetaHLF₇₂_eq_HLL₁₉₆, thetaHLL₁₉₆_eq_HLF₇₃g, thetaHLF₇₃g_eq_HLF₇₃, thetaHLF₇₃_eq_HLL₁₉₈, thetaHLL₁₉₈_eq_HLL₂₀₀, thetaHLL₂₀₀_eq_HLF₇₄g, thetaHLF₇₄g_eq_HLF₇₄, thetaHLF₇₄_eq_HLL₂₀₂, thetaHLL₂₀₂_eq_HLF₇₅g, thetaHLF₇₅g_eq_HLF₇₅, thetaHLF₇₅_eq_HLF₇₆g, thetaHLF₇₆g_eq_HLF₇₆, thetaHLF₇₆_eq_HLL₂₀₄, thetaHLL₂₀₄_eq_HLF₇₇g, thetaHLF₇₇g_eq_HLF₇₇, thetaHLF₇₇_eq_HLL₂₀₆, thetaHLL₂₀₆_eq_HLF₇₈g, thetaHLF₇₈g_eq_HLF₇₈, thetaHLF₇₈_eq_HLL₂₁₀, thetaHLL₂₁₀_eq_HLF₇₉g, thetaHLF₇₉g_eq_HLF₇₉, thetaHLF₇₉_eq_HLL₂₁₈, thetaHLL₂₁₈_eq_HLL₂₂₀, thetaHLL₂₂₀_eq_HLF₈₀g, thetaHLF₈₀g_eq_HLF₈₀, thetaHLF₈₀_eq_HLL₂₂₂, thetaHLL₂₂₂_eq_HLF₈₁g, thetaHLF₈₁g_eq_HLF₈₁, thetaHLF₈₁_eq_HLD₁₃₄, thetaHLD₁₃₄_eq_HLD₁₃₅, thetaHLD₁₃₅_eq_HLL₂₂₈, thetaHLL₂₂₈_eq_HLL₂₃₂, thetaHLL₂₃₂_eq_HLF₈₄g, thetaHLF₈₄g_eq_HLF₈₄, thetaHLF₈₄_eq_HLF₈₅g, thetaHLF₈₅g_eq_HLF₈₅, thetaHLF₈₅_eq_HLL₂₃₆, thetaHLL₂₃₆_eq_HLF₈₆g, thetaHLF₈₆g_eq_HLF₈₆, thetaHLF₈₆_eq_HLF₈₇g, thetaHLF₈₇g_eq_HLF₈₇, thetaHLF₈₇_eq_HLL₂₃₈, thetaHLL₂₃₈_eq_HLF₈₈g, thetaHLF₈₈g_eq_HLF₈₈, thetaHLF₈₈_eq_HLL₂₄₀, thetaHLL₂₄₀_eq_HLF₈₉g, thetaHLF₈₉g_eq_HLF₈₉, thetaHLF₈₉_eq_HLF₉₀g, thetaHLF₉₀g_eq_HLF₉₀, thetaHLF₉₀_eq_HLF₉₁g, thetaHLF₉₁g_eq_HLF₉₁, thetaHLF₉₁_eq_HLF₉₂g, thetaHLF₉₂g_eq_HLF₉₂, thetaHLF₉₂_eq_HLF₉₃g, thetaHLF₉₃g_eq_HLF₉₃, thetaHLF₉₃_eq_HLF₉₄g, thetaHLF₉₄g_eq_HLF₉₄, thetaHLF₉₄_eq_HLF₉₅g, thetaHLF₉₅g_eq_HLF₉₅, thetaHLF₉₅_eq_HLD₁₃₇, thetaHLD₁₃₇_eq_HLD₁₃₉, thetaHLD₁₃₉_eq_HLD₁₄₁, thetaHLD₁₄₁_eq_HLD₁₄₂, thetaHLD₁₄₂_eq_HLD₁₄₄, thetaHLD₁₄₄_eq_HLD₁₄₆, thetaHLD₁₄₆_eq_HLD₁₄₈, thetaHLD₁₄₈_eq_HLD₁₅₀, thetaHLD₁₅₀_eq_HLD₁₅₁, thetaHLD₁₅₁_eq_HLD₁₅₃, thetaHLD₁₅₃_eq_HLD₁₅₅, thetaHLD₁₅₅_eq_HLD₁₅₇, thetaHLD₁₅₇_eq_HLD₁₅₉, thetaHLD₁₅₉_eq_HLD₁₆₁, thetaHLD₁₆₁_eq_HLD₁₆₃, thetaHLD₁₆₃_eq_HLD₁₆₅, thetaHLD₁₆₅_eq_HLD₁₆₇]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- **`HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` is the identity of `Word₀₂`**: after KYB′#2, SL-R (twice) and FN#2 every cell of the head has its inverse among the cells of r3–r6 (inverse pairs brought together by exchanges and by the triangle identities). -/
theorem headL₀_eq_refl (R R' S S' : B) : cyclicShiftThetaHL₀ R R' S S' = Iso.refl _ := by
  rw [headL₀_eq_last]
  unfold cyclicShiftThetaHLD₁₆₇ cyclicShiftThetaHLD₁₆₆ cyclicShiftThetaHLF₁₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem headE₁_steps_refl (R R' S S' : B) :
    cyclicShiftThetaHeadE₁ R R' S S' ≪≫ (cyclicShiftThetaStep6E R R' S S').symm ≪≫ (cyclicShiftReduce₀Step5 R R' S S').symm ≪≫ (cyclicShiftReduce₀Step4 R R' S S').symm ≪≫ (cyclicShiftReduce₀Step3 R R' S S').symm = Iso.refl _ := by
  rw [headE₁_steps_eq, headL₀_eq_refl]

/-- **The head behind r1, r2 is r3 … r6**: `HeadE₁ = Step3 ≪≫ Step4 ≪≫ Step5 ≪≫ Step6` (`Step6` in its form with the seven letters). -/
theorem headE₁_eq_steps (R R' S S' : B) :
    cyclicShiftThetaHeadE₁ R R' S S' = cyclicShiftReduce₀Step3 R R' S S' ≪≫ cyclicShiftReduce₀Step4 R R' S S' ≪≫ cyclicShiftReduce₀Step5 R R' S S' ≪≫ cyclicShiftThetaStep6E R R' S S' := by
  have h := headE₁_steps_refl R R' S S'
  have h2 : (cyclicShiftThetaHeadE₁ R R' S S' ≪≫ (cyclicShiftThetaStep6E R R' S S').symm ≪≫ (cyclicShiftReduce₀Step5 R R' S S').symm ≪≫ (cyclicShiftReduce₀Step4 R R' S S').symm ≪≫ (cyclicShiftReduce₀Step3 R R' S S').symm) ≪≫ cyclicShiftReduce₀Step3 R R' S S' ≪≫ cyclicShiftReduce₀Step4 R R' S S' ≪≫ cyclicShiftReduce₀Step5 R R' S S' ≪≫ cyclicShiftThetaStep6E R R' S S' = cyclicShiftThetaHeadE₁ R R' S S' := by
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [h, Iso.refl_trans] at h2
  exact h2.symm

/-- **(Θ-head)** (DESIGN57 §7.6.P0; hypothesis `hH` of `middleΘ_eq_canon_of_halves'`, Region6fT18): the head of the Θ-half behind the dressing, followed by `Ω`, is the canonical reduction `cyclicShiftReduce₀` of `Word₀` to the minimal word. Regions H1–H4 (Region6fT20a–y, T23, T24: `D₀ ≪≫ HeadΘ₁₀ = HeadG₁`), the junction with r1, r2 (T25), the elementary form of `HeadG₂ ≪≫ Ω` (T26), and r3–r6 (this file: KYB′#2, SL-R, FN#2). -/
theorem thetaHead_eq_reduce₀ (R R' S S' : B) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftThetaOmega R R' S S' = cyclicShiftReduce₀ R R' S S' :=
  (dressing₀_headΘ₁₀_omega_eq R R' S S').trans
    (congrArg (fun x => cyclicShiftReduce₀Step1 R R' S S' ≪≫ cyclicShiftReduce₀Step2 R R' S S' ≪≫ x) (headE₁_eq_steps R R' S S'))

end BraidedMonoidalBicategory
end Cattrace
