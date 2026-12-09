import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT27i

/-!
# Region 6f, Θ-half, Stage 3, part 27 — the head against r3–r6: `thetaHead_eq_reduce₀` — part 10 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H5–H8). `cyclicShiftThetaHeadE₁` (Region6fT26p: the head behind r1, r2 followed by Ω, in elementary cells) is compared with the steps r3–r6 of the canonical reduction: the chain `cyclicShiftThetaHL₀ = HeadE₁ ≪≫ Step6⁻¹ ≪≫ Step5⁻¹ ≪≫ Step4⁻¹ ≪≫ Step3⁻¹` on `Word₀₂` is reduced to the identity. Bricks: **KYB′#2** `braid_kill_through_yangBaxter_second_eq_tensorRight R S S' R'` (the head's Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'` with the kill of `ν_{S',S}` becomes r3's `tensorRightIso₆₆ (breenFramedIsoMirror R S' S).symm R'` with the kill in the slot `(− ⊗ R) ⊗ R'`; H5), **SL-R** `whiskerRightEquivCounit_nested_eq (syllepsis S' S) R R'` (that kill is the block kill in the slot `− ⊗ (R ⊗ R')`), **FN#2** `braid_kill_through_interchange_left_eq S' S R R'` (the head's far move `(braidInterchange S R S' R')⁻¹` with the block kill becomes r4's `braidInterchange S' R S R'` with the block kill in the slot `− ⊗ (R' ⊗ R)`; H7), **SL-R** at `(R', R)` on the inverse of r5's kill. Everything else — H6 (the far move past r3's Yang–Baxter) and H8 (Ω and the frames against r6: the pentagonators `R S' S R'`, `S' R S R'`, `S' S R R'`, and against r5, r4, r3: `S S' R' R`, `S S' R R'`, `S R S' R'`) — is the cancellation of inverse pairs by exchanges and triangle identities, found by the automatic reducer. `cyclicShiftReduce₀Step6` ends at the def `cyclicShiftMinWord`; its copy `cyclicShiftThetaStep6E` has the seven letters in its type (`reduce₀Step6_eq_E`, by `rfl`). Result: **`thetaHead_eq_reduce₀`**. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h7.py`).

This module:
* reduction step 5: slide assocUnit (S ⊗ S') R' R after, then cancel; cancel (assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm with step 27 (right, 1 runs)
* reduction step 6: cancel (tensorIdRight (braid S' S) R' R).symm with step 27 (right, 2 runs)
* reduction step 7: slide assocUnit (S' ⊗ S) R' R after, then cancel; cancel (assocCounit (S' ⊗ S) R' R).symm with step 25 (right, 2 runs)

Continued in Region6fT27k.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₅₄_eq_HLF₅₅g (R R' S S' : B) : cyclicShiftThetaHLF₅₄ R R' S S' = cyclicShiftThetaHLF₅₅g R R' S S' := by
  unfold cyclicShiftThetaHLF₅₄ cyclicShiftThetaHLF₅₅g cyclicShiftThetaHLPair₂₇x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 5. -/
def cyclicShiftThetaHLF₅₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) ((assocNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (whiskerRightIso (assocNat (braid S' S) (𝟙 R') (𝟙 R)) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (tensorIdRight (braid S' S) R' R) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₅₅g_eq_HLF₅₅ (R R' S S' : B) : cyclicShiftThetaHLF₅₅g R R' S S' = cyclicShiftThetaHLF₅₅ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₅g cyclicShiftThetaHLF₅₅
  rw [show whiskerRightIso (assocUnit (S ⊗ S') R' R) (assoc (S ⊗ S') R' R) = λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S ⊗ S') R' R) (assocCounit (S ⊗ S') R' R) (assocUnit_assocCounit_left (S ⊗ S') R' R)]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₂ (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₁ R R' S S' ≪⊗≫
    whiskerLeftIso (((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) ((assocNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₃ (R R' S S' : B) :
    assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≅
      (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R' R) (assocNat (braid S' S) (𝟙 R') (𝟙 R)) ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    tensorIdRight (braid S' S) R' R ≪⊗≫
    Iso.refl _

/-- `HLF₅₅` cut into segments. -/
def cyclicShiftThetaHLL₁₆₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₃ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₅₅_eq_HLL₁₆₁ (R R' S S' : B) : cyclicShiftThetaHLF₅₅ R R' S S' = cyclicShiftThetaHLL₁₆₁ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₅ cyclicShiftThetaHLL₁₆₁ cyclicShiftThetaHLSeg₉₂ cyclicShiftThetaHLSeg₉₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLF₅₅_eq_HLL₁₆₁_cut (R R' S S' : B) : cyclicShiftThetaHLF₅₅ R R' S S' = cyclicShiftThetaHLL₁₆₁ R R' S S' := by
  rw [thetaHLF₅₅_eq_HLL₁₆₁]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₄ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)).symm ≪⊗≫
    ((whiskerRightIso (tensorIdRight (braid S' S) R' R) (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) (tensorIdRight (braid S S') R' R)).symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₉₁` cut into segments. -/
def cyclicShiftThetaHLL₁₆₂ (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₄ R R' S S') ≪⊗≫
    whiskerRightIso ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₉₁_eq_HLL₁₆₂ (R R' S S' : B) : cyclicShiftThetaHLSeg₉₁ R R' S S' = cyclicShiftThetaHLL₁₆₂ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₉₁ cyclicShiftThetaHLL₁₆₂ cyclicShiftThetaHLSeg₉₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₉₁_eq_HLL₁₆₂_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₉₁ R R' S S' = cyclicShiftThetaHLL₁₆₂ R R' S S' := by
  rw [thetaHLSeg₉₁_eq_HLL₁₆₂]

/-- `HLSeg₉₂` with `HLSeg₉₁` cut into segments. -/
def cyclicShiftThetaHLL₁₆₃ (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLL₁₆₂ R R' S S' ≪⊗≫
    whiskerLeftIso (((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) ((assocNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₉₂_eq_HLL₁₆₃ (R R' S S' : B) : cyclicShiftThetaHLSeg₉₂ R R' S S' = cyclicShiftThetaHLL₁₆₃ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₉₂ cyclicShiftThetaHLL₁₆₃
  rw [thetaHLSeg₉₁_eq_HLL₁₆₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHLPair₂₈Y (R R' S S' : B) :
    (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≅
      assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) ((assocNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₂₈ (R R' S S' : B) := whiskerRightIso ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLPair₂₈Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₂₈x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLPair₂₈Y R R' S S') ≪≫ whiskerRightIso ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm) _

theorem thetaHLPair₂₈_eq (R R' S S' : B) : cyclicShiftThetaHLPair₂₈ R R' S S' = cyclicShiftThetaHLPair₂₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FN#2 and SL-R, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₅₆g (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₄ R R' S S') ≪⊗≫
    cyclicShiftThetaHLPair₂₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₆₃_eq_HLF₅₆g (R R' S S' : B) : cyclicShiftThetaHLL₁₆₃ R R' S S' = cyclicShiftThetaHLF₅₆g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₆₃ cyclicShiftThetaHLF₅₆g cyclicShiftThetaHLL₁₆₂ cyclicShiftThetaHLPair₂₈ cyclicShiftThetaHLPair₂₈Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 5. -/
def cyclicShiftThetaHLF₅₆ (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₄ R R' S S') ≪⊗≫
    cyclicShiftThetaHLPair₂₈x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₅₆g_eq_HLF₅₆ (R R' S S' : B) : cyclicShiftThetaHLF₅₆g R R' S S' = cyclicShiftThetaHLF₅₆ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₆g cyclicShiftThetaHLF₅₆
  rw [thetaHLPair₂₈_eq]

theorem thetaHLSeg₉₂_eq_HLF₅₆_d (R R' S S' : B) : cyclicShiftThetaHLSeg₉₂ R R' S S' = cyclicShiftThetaHLF₅₆ R R' S S' := by
  rw [thetaHLSeg₉₂_eq_HLL₁₆₃, thetaHLL₁₆₃_eq_HLF₅₆g, thetaHLF₅₆g_eq_HLF₅₆]

/-- `HLL₁₆₁` with `HLSeg₉₂` replaced by `HLF₅₆`. -/
def cyclicShiftThetaHLD₁₂₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (cyclicShiftThetaHLF₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₃ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLL₁₆₁_eq_HLD₁₂₈ (R R' S S' : B) : cyclicShiftThetaHLL₁₆₁ R R' S S' = cyclicShiftThetaHLD₁₂₈ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₆₁ cyclicShiftThetaHLD₁₂₈
  rw [thetaHLSeg₉₂_eq_HLF₅₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₅ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (cyclicShiftThetaHLPair₂₈Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLF₅₆` cut into segments. -/
def cyclicShiftThetaHLL₁₆₄ (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₅ R R' S S') ≪⊗≫
    whiskerRightIso ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₅₆_eq_HLL₁₆₄ (R R' S S' : B) : cyclicShiftThetaHLF₅₆ R R' S S' = cyclicShiftThetaHLL₁₆₄ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₆ cyclicShiftThetaHLL₁₆₄ cyclicShiftThetaHLPair₂₈x cyclicShiftThetaHLSeg₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLF₅₆_eq_HLL₁₆₄_cut (R R' S S' : B) : cyclicShiftThetaHLF₅₆ R R' S S' = cyclicShiftThetaHLL₁₆₄ R R' S S' := by
  rw [thetaHLF₅₆_eq_HLL₁₆₄]

/-- `HLD₁₂₈` with `HLF₅₆` cut into segments. -/
def cyclicShiftThetaHLL₁₆₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (cyclicShiftThetaHLL₁₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₃ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₂₈_eq_HLL₁₆₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₂₈ R R' S S' = cyclicShiftThetaHLL₁₆₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₂₈ cyclicShiftThetaHLL₁₆₅
  rw [thetaHLF₅₆_eq_HLL₁₆₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₆ (R R' S S' : B) :
    assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≅
      (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    tensorIdRight (braid S' S) R' R ≪⊗≫
    Iso.refl _

/-- `HLSeg₉₃` cut into segments. -/
def cyclicShiftThetaHLL₁₆₆ (R R' S S' : B) :
    assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ S') R' R ≅
      (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R' R) (assocNat (braid S' S) (𝟙 R') (𝟙 R)) ≪⊗≫
    cyclicShiftThetaHLSeg₉₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₉₃_eq_HLL₁₆₆ (R R' S S' : B) : cyclicShiftThetaHLSeg₉₃ R R' S S' = cyclicShiftThetaHLL₁₆₆ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₉₃ cyclicShiftThetaHLL₁₆₆ cyclicShiftThetaHLSeg₉₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₉₃_eq_HLL₁₆₆_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₉₃ R R' S S' = cyclicShiftThetaHLL₁₆₆ R R' S S' := by
  rw [thetaHLSeg₉₃_eq_HLL₁₆₆]

/-- `HLD₁₂₈` with `HLSeg₉₃` cut into segments. -/
def cyclicShiftThetaHLL₁₆₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (cyclicShiftThetaHLL₁₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLL₁₆₆ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLL₁₆₅_eq_HLL₁₆₇ (R R' S S' : B) : cyclicShiftThetaHLL₁₆₅ R R' S S' = cyclicShiftThetaHLL₁₆₇ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₆₅ cyclicShiftThetaHLL₁₆₇
  rw [thetaHLSeg₉₃_eq_HLL₁₆₆_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₂₄ (R R' S S' : B) := ((assocNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ≪≫ (assocNat (braid S' S) (𝟙 R') (𝟙 R))

theorem thetaHLPairC₂₄_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₂₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After FN#2 and SL-R, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₅₇g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (whiskerRightIso (cyclicShiftThetaHLPairC₂₄ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₆ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₆₇_eq_HLF₅₇g (R R' S S' : B) : cyclicShiftThetaHLL₁₆₇ R R' S S' = cyclicShiftThetaHLF₅₇g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₆₇ cyclicShiftThetaHLF₅₇g cyclicShiftThetaHLL₁₆₄ cyclicShiftThetaHLL₁₆₆ cyclicShiftThetaHLPairC₂₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 5. -/
def cyclicShiftThetaHLF₅₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₆ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₅₇g_eq_HLF₅₇ (R R' S S' : B) : cyclicShiftThetaHLF₅₇g R R' S S' = cyclicShiftThetaHLF₅₇ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₇g cyclicShiftThetaHLF₅₇
  rw [thetaHLPairC₂₄_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₇ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)).symm ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ((tensorIdRight (braid S S') R' R).symm) ≪⊗≫
    Iso.refl _

/-- `HLSeg₉₄` cut into segments. -/
def cyclicShiftThetaHLL₁₆₈ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₇ R R' S S' ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid S' S) R' R).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLSeg₉₄_eq_HLL₁₆₈ (R R' S S' : B) : cyclicShiftThetaHLSeg₉₄ R R' S S' = cyclicShiftThetaHLL₁₆₈ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₉₄ cyclicShiftThetaHLL₁₆₈ cyclicShiftThetaHLSeg₉₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLSeg₉₄_eq_HLL₁₆₈_cut (R R' S S' : B) : cyclicShiftThetaHLSeg₉₄ R R' S S' = cyclicShiftThetaHLL₁₆₈ R R' S S' := by
  rw [thetaHLSeg₉₄_eq_HLL₁₆₈]

/-- `HLSeg₉₅` with `HLSeg₉₄` cut into segments. -/
def cyclicShiftThetaHLL₁₆₉ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLL₁₆₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (cyclicShiftThetaHLPair₂₈Y R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLSeg₉₅_eq_HLL₁₆₉ (R R' S S' : B) : cyclicShiftThetaHLSeg₉₅ R R' S S' = cyclicShiftThetaHLL₁₆₉ R R' S S' := by
  unfold cyclicShiftThetaHLSeg₉₅ cyclicShiftThetaHLL₁₆₉
  rw [thetaHLSeg₉₄_eq_HLL₁₆₈_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₂₉ (R R' S S' : B) := whiskerRightIso ((tensorIdRight (braid S' S) R' R).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHLPair₂₈Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₂₉x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHLPair₂₈Y R R' S S') ≪≫ whiskerRightIso ((tensorIdRight (braid S' S) R' R).symm) _

theorem thetaHLPair₂₉_eq (R R' S S' : B) : cyclicShiftThetaHLPair₂₉ R R' S S' = cyclicShiftThetaHLPair₂₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After FN#2 and SL-R, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₅₈g (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₇ R R' S S' ≪⊗≫
    cyclicShiftThetaHLPair₂₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₆₉_eq_HLF₅₈g (R R' S S' : B) : cyclicShiftThetaHLL₁₆₉ R R' S S' = cyclicShiftThetaHLF₅₈g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₆₉ cyclicShiftThetaHLF₅₈g cyclicShiftThetaHLL₁₆₈ cyclicShiftThetaHLPair₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 6. -/
def cyclicShiftThetaHLF₅₈ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₇ R R' S S' ≪⊗≫
    cyclicShiftThetaHLPair₂₉x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₅₈g_eq_HLF₅₈ (R R' S S' : B) : cyclicShiftThetaHLF₅₈g R R' S S' = cyclicShiftThetaHLF₅₈ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₈g cyclicShiftThetaHLF₅₈
  rw [thetaHLPair₂₉_eq]

theorem thetaHLSeg₉₅_eq_HLF₅₈_d (R R' S S' : B) : cyclicShiftThetaHLSeg₉₅ R R' S S' = cyclicShiftThetaHLF₅₈ R R' S S' := by
  rw [thetaHLSeg₉₅_eq_HLL₁₆₉, thetaHLL₁₆₉_eq_HLF₅₈g, thetaHLF₅₈g_eq_HLF₅₈]

/-- `HLF₅₇` with `HLSeg₉₅` replaced by `HLF₅₈`. -/
def cyclicShiftThetaHLD₁₂₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLF₅₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₆ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₅₇_eq_HLD₁₂₉ (R R' S S' : B) : cyclicShiftThetaHLF₅₇ R R' S S' = cyclicShiftThetaHLD₁₂₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₇ cyclicShiftThetaHLD₁₂₉
  rw [thetaHLSeg₉₅_eq_HLF₅₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₈ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (cyclicShiftThetaHLPair₂₈Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLF₅₈` cut into segments. -/
def cyclicShiftThetaHLL₁₇₀ (R R' S S' : B) :
    𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHLSeg₉₈ R R' S S' ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid S' S) R' R).symm) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₅₈_eq_HLL₁₇₀ (R R' S S' : B) : cyclicShiftThetaHLF₅₈ R R' S S' = cyclicShiftThetaHLL₁₇₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₈ cyclicShiftThetaHLL₁₇₀ cyclicShiftThetaHLPair₂₉x cyclicShiftThetaHLSeg₉₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLF₅₈_eq_HLL₁₇₀_cut (R R' S S' : B) : cyclicShiftThetaHLF₅₈ R R' S S' = cyclicShiftThetaHLL₁₇₀ R R' S S' := by
  rw [thetaHLF₅₈_eq_HLL₁₇₀]

/-- `HLD₁₂₉` with `HLF₅₈` cut into segments. -/
def cyclicShiftThetaHLL₁₇₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLL₁₇₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)))) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₉₆ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₂₉_eq_HLL₁₇₁ (R R' S S' : B) : cyclicShiftThetaHLD₁₂₉ R R' S S' = cyclicShiftThetaHLL₁₇₁ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₂₉ cyclicShiftThetaHLL₁₇₁
  rw [thetaHLF₅₈_eq_HLL₁₇₀_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHLPair₃₀ (R R' S S' : B) := whiskerLeftIso _ ((tensorIdRight (braid S' S) R' R).symm) ≪≫ whiskerRightIso (assocCounit (S' ⊗ S) R' R) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHLPair₃₀x (R R' S S' : B) := whiskerRightIso (assocCounit (S' ⊗ S) R' R) _ ≪≫ whiskerLeftIso _ ((tensorIdRight (braid S' S) R' R).symm)

theorem thetaHLPair₃₀_eq (R R' S S' : B) : cyclicShiftThetaHLPair₃₀ R R' S S' = cyclicShiftThetaHLPair₃₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After FN#2 and SL-R, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₅₉g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLPair₃₀ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (tensorIdRight (braid S' S) R' R) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₇₁_eq_HLF₅₉g (R R' S S' : B) : cyclicShiftThetaHLL₁₇₁ R R' S S' = cyclicShiftThetaHLF₅₉g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₇₁ cyclicShiftThetaHLF₅₉g cyclicShiftThetaHLL₁₇₀ cyclicShiftThetaHLSeg₉₆ cyclicShiftThetaHLPair₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 6. -/
def cyclicShiftThetaHLF₅₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLPair₃₀x R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (tensorIdRight (braid S' S) R' R) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₅₉g_eq_HLF₅₉ (R R' S S' : B) : cyclicShiftThetaHLF₅₉g R R' S S' = cyclicShiftThetaHLF₅₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₅₉g cyclicShiftThetaHLF₅₉
  rw [thetaHLPair₃₀_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHLPairC₂₅ (R R' S S' : B) := ((tensorIdRight (braid S' S) R' R).symm) ≪≫ (tensorIdRight (braid S' S) R' R)

theorem thetaHLPairC₂₅_eq (R R' S S' : B) : cyclicShiftThetaHLPairC₂₅ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After FN#2 and SL-R, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₆₀g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLPairC₂₅ R R' S S') (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLF₅₉_eq_HLF₆₀g (R R' S S' : B) : cyclicShiftThetaHLF₅₉ R R' S S' = cyclicShiftThetaHLF₆₀g R R' S S' := by
  unfold cyclicShiftThetaHLF₅₉ cyclicShiftThetaHLF₆₀g cyclicShiftThetaHLPair₃₀x cyclicShiftThetaHLPairC₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 6. -/
def cyclicShiftThetaHLF₆₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLD₁₂₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (Iso.refl ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)))) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₆₀g_eq_HLF₆₀ (R R' S S' : B) : cyclicShiftThetaHLF₆₀g R R' S S' = cyclicShiftThetaHLF₆₀ R R' S S' := by
  unfold cyclicShiftThetaHLF₆₀g cyclicShiftThetaHLF₆₀
  rw [thetaHLPairC₂₅_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₉₉ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit S S' R) R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₈₄ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R) (cyclicShiftThetaHLSeg₈₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₀₀ (R R' S S' : B) :
    assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (assocNat (braid S S') (𝟙 R') (𝟙 R)) ≪⊗≫
    whiskerRightIso (assocCounit (S ⊗ S') R' R) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    tensorIdRight (braid S S') R' R ≪⊗≫
    Iso.refl _

/-- `HLN₂` cut into segments. -/
def cyclicShiftThetaHLL₁₇₂ (R R' S S' : B) :
    assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₉₉ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₀ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLN₂_eq_HLL₁₇₂ (R R' S S' : B) : cyclicShiftThetaHLN₂ R R' S S' = cyclicShiftThetaHLL₁₇₂ R R' S S' := by
  unfold cyclicShiftThetaHLN₂ cyclicShiftThetaHLL₁₇₂ vmate cyclicShiftThetaHLSeg₉₉ cyclicShiftThetaHLSeg₁₀₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLN₂_eq_HLL₁₇₂_cut (R R' S S' : B) : cyclicShiftThetaHLN₂ R R' S S' = cyclicShiftThetaHLL₁₇₂ R R' S S' := by
  rw [thetaHLN₂_eq_HLL₁₇₂]

/-- `HLD₁₁₂` with `HLN₂` cut into segments. -/
def cyclicShiftThetaHLL₁₇₃ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₇₂ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₁₂_eq_HLL₁₇₃ (R R' S S' : B) : cyclicShiftThetaHLD₁₁₂ R R' S S' = cyclicShiftThetaHLL₁₇₃ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₁₂ cyclicShiftThetaHLL₁₇₃
  rw [thetaHLN₂_eq_HLL₁₇₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₀₁ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₉₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLD₁₁₂` cut into segments. -/
def cyclicShiftThetaHLL₁₇₄ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₀₁ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₀ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₇₃_eq_HLL₁₇₄ (R R' S S' : B) : cyclicShiftThetaHLL₁₇₃ R R' S S' = cyclicShiftThetaHLL₁₇₄ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₇₃ cyclicShiftThetaHLL₁₇₄ cyclicShiftThetaHLL₁₇₂ cyclicShiftThetaHLSeg₁₀₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLD₁₁₂_eq_HLL₁₇₄_cut (R R' S S' : B) : cyclicShiftThetaHLD₁₁₂ R R' S S' = cyclicShiftThetaHLL₁₇₄ R R' S S' := by
  rw [thetaHLD₁₁₂_eq_HLL₁₇₃, thetaHLL₁₇₃_eq_HLL₁₇₄]

/-- `HLD₁₁₃` with `HLD₁₁₂` cut into segments. -/
def cyclicShiftThetaHLL₁₇₅ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₇₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₁₃_eq_HLL₁₇₅ (R R' S S' : B) : cyclicShiftThetaHLD₁₁₃ R R' S S' = cyclicShiftThetaHLL₁₇₅ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₁₃ cyclicShiftThetaHLL₁₇₅
  rw [thetaHLD₁₁₂_eq_HLL₁₇₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₀₂ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLSeg₁₀₁ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HLD₁₁₃` cut into segments. -/
def cyclicShiftThetaHLL₁₇₆ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₀₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₀ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₇₅_eq_HLL₁₇₆ (R R' S S' : B) : cyclicShiftThetaHLL₁₇₅ R R' S S' = cyclicShiftThetaHLL₁₇₆ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₇₅ cyclicShiftThetaHLL₁₇₆ cyclicShiftThetaHLL₁₇₄ cyclicShiftThetaHLSeg₁₀₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLD₁₁₃_eq_HLL₁₇₆_cut (R R' S S' : B) : cyclicShiftThetaHLD₁₁₃ R R' S S' = cyclicShiftThetaHLL₁₇₆ R R' S S' := by
  rw [thetaHLD₁₁₃_eq_HLL₁₇₅, thetaHLL₁₇₅_eq_HLL₁₇₆]

/-- `HLD₁₂₆` with `HLD₁₁₃` cut into segments. -/
def cyclicShiftThetaHLL₁₇₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHLL₁₇₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange S' R S R') (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ S) ⊗ₘ braid R R') (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)) ≪⊗≫ Iso.refl _ : (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≅ 𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLF₅₃ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHLD₁₂₆_eq_HLL₁₇₇ (R R' S S' : B) : cyclicShiftThetaHLD₁₂₆ R R' S S' = cyclicShiftThetaHLL₁₇₇ R R' S S' := by
  unfold cyclicShiftThetaHLD₁₂₆ cyclicShiftThetaHLL₁₇₇
  rw [thetaHLD₁₁₃_eq_HLL₁₇₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₀₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (cyclicShiftThetaHLSeg₁₀₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLPair₃Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ((Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange S' R S R') (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ S) ⊗ₘ braid R R') (whiskerRightEquivCounit (syllepsis S' S) (R' ⊗ R)) ≪⊗≫ Iso.refl _ : (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≅ 𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `HLD₁₂₆` cut into segments. -/
def cyclicShiftThetaHLL₁₇₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₇₇_eq_HLL₁₇₈ (R R' S S' : B) : cyclicShiftThetaHLL₁₇₇ R R' S S' = cyclicShiftThetaHLL₁₇₈ R R' S S' := by
  unfold cyclicShiftThetaHLL₁₇₇ cyclicShiftThetaHLL₁₇₈ cyclicShiftThetaHLL₁₇₆ cyclicShiftThetaHLF₅₃ cyclicShiftThetaHLSeg₁₀₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHLD₁₂₆_eq_HLL₁₇₈_cut (R R' S S' : B) : cyclicShiftThetaHLD₁₂₆ R R' S S' = cyclicShiftThetaHLL₁₇₈ R R' S S' := by
  rw [thetaHLD₁₂₆_eq_HLL₁₇₇, thetaHLL₁₇₇_eq_HLL₁₇₈]

/-- `HLF₆₀` with `HLD₁₂₆` cut into segments. -/
def cyclicShiftThetaHLL₁₇₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLL₁₇₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (Iso.refl ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)))) (assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₆₀_eq_HLL₁₇₉ (R R' S S' : B) : cyclicShiftThetaHLF₆₀ R R' S S' = cyclicShiftThetaHLL₁₇₉ R R' S S' := by
  unfold cyclicShiftThetaHLF₆₀ cyclicShiftThetaHLL₁₇₉
  rw [thetaHLD₁₂₆_eq_HLL₁₇₈_cut]

/-- After FN#2 and SL-R, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftThetaHLF₆₁g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₃ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHLL₁₇₉_eq_HLF₆₁g (R R' S S' : B) : cyclicShiftThetaHLL₁₇₉ R R' S S' = cyclicShiftThetaHLF₆₁g R R' S S' := by
  unfold cyclicShiftThetaHLL₁₇₉ cyclicShiftThetaHLF₆₁g cyclicShiftThetaHLL₁₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After FN#2 and SL-R, reduction step 7. -/
def cyclicShiftThetaHLF₆₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₃ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHLF₆₁g_eq_HLF₆₁ (R R' S S' : B) : cyclicShiftThetaHLF₆₁g R R' S S' = cyclicShiftThetaHLF₆₁ R R' S S' := by
  unfold cyclicShiftThetaHLF₆₁g cyclicShiftThetaHLF₆₁
  rw [show whiskerRightIso (assocUnit (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) = λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) (assocUnit_assocCounit_left (S' ⊗ S) R' R)]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₀₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHLSeg₁₀₃ R R' S S') (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHLSeg₁₀₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) (cyclicShiftThetaHLSeg₉₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHLSeg₈₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HLF₆₁` cut into segments. -/
def cyclicShiftThetaHLL₁₈₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHLSeg₁₀₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHLSeg₁₀₄ R R' S S') ≪⊗≫
    cyclicShiftThetaHLSeg₁₀₅ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
