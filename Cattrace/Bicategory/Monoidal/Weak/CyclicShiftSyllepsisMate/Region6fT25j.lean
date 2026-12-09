import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT25i

/-!
# Region 6f, Θ-half, Stage 3, part 25 — the junction of the head with r1, r2 of `cyclicShiftReduce₀` — part 10 of 11

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, after H4). The canonical reduction is peeled off the head from the left: the chain `cyclicShiftThetaHJ₀ = Step2⁻¹ ≪≫ Step1⁻¹ ≪≫ HeadG₁` on `Word₀₂` (HeadG₁ = `D₀ ≪≫ HeadΘ₁₀` after H1–H4, Region6fT24b) is reduced to `cyclicShiftThetaHeadG₂`. Steps: `a•`'s naturality cells are read as vertical mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`), kills written `whiskerRightEquivCounit η.symm W` as inverse whiskered units (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`); the frames are opened into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) and the automatic reducer cancels r1's frame `cyclicShiftFrameA` (`pentVar₃ S R' R S'`) against the head's P-brick frame, `HexToHalfLeft⁻¹`, Φ_m, Φ_R (both pentagonators `pentagonator S R' R S'`, `pentagonator S R' S' R` cancel); the inverse of r2's kill in the slot `(S ⊗ −) ⊗ R` is rewritten by SL-mid (`whiskerEquivCounit_mid_eq S (syllepsis S' R') R`, Region6fT20g) into the inverse of the head's kill in the slot `S ⊗ (− ⊗ R)` and two naturalities of `a`, which cancel; then r1's Yang–Baxter cell `tensorLeftIso₆₆ S (breenFramedIsoMirror R S' R').symm` cancels the head's. Every step is a named equation between explicit chains, written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h5.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting). Result: `dressing₀_headΘ₁₀_eq₂ : D₀ ≪≫ HeadΘ₁₀ = Step1 ≪≫ Step2 ≪≫ cyclicShiftThetaHeadG₂`.

This module:
* SL-mid (`whiskerEquivCounit_mid_eq S (syllepsis S' R') R`, Region6fT20g): r2's kill in the slot `(S ⊗ −) ⊗ R` against the head's kill in the slot `S ⊗ (− ⊗ R)`
* reduction step 1: cancel (assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm with step 10 (right, 3 runs)
* reduction step 2: slide assocUnit S (R' ⊗ S') R after, then cancel; cancel (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm with step 4 (right, 1 runs)

Continued in Region6fT25k.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJB₁g_eq_HJB₁ (R R' S S' : B) : cyclicShiftThetaHJB₁g R R' S S' = cyclicShiftThetaHJB₁ R R' S S' := by
  unfold cyclicShiftThetaHJB₁g cyclicShiftThetaHJB₁
  rw [show (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R) (assoc S (S' ⊗ R') R) ≪≫ λ_ (assoc S (S' ⊗ R') R)).symm = _ from congrArg Iso.symm (whiskerEquivCounit_mid_eq S (syllepsis S' R') R)]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₇₀_eq_HJB₁_d (R R' S S' : B) : cyclicShiftThetaHJF₇₀ R R' S S' = cyclicShiftThetaHJB₁ R R' S S' := by
  rw [thetaHJF₇₀_eq_HJB₁g, thetaHJB₁g_eq_HJB₁]

/-- `HJD₁₆₂` with `HJF₇₀` replaced by `HJB₁`. -/
def cyclicShiftThetaHJD₁₆₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJB₁ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₂_eq_HJD₁₆₃ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₂ R R' S S' = cyclicShiftThetaHJD₁₆₃ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₂ cyclicShiftThetaHJD₁₆₃
  rw [thetaHJF₇₀_eq_HJB₁_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₇₆ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    assocUnit S (S' ⊗ R') R ≪⊗≫
    whiskerLeftIso (assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₇₇ (R R' S S' : B) :
    assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)) ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm) ≪⊗≫
    whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₇₈ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₇₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- `HJB₁` cut into segments. -/
def cyclicShiftThetaHJL₁₁₇ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHJSeg₇₇ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₇₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJB₁_eq_HJL₁₁₇ (R R' S S' : B) : cyclicShiftThetaHJB₁ R R' S S' = cyclicShiftThetaHJL₁₁₇ R R' S S' := by
  unfold cyclicShiftThetaHJB₁ cyclicShiftThetaHJL₁₁₇ cyclicShiftThetaHJSeg₇₆ cyclicShiftThetaHJSeg₇₇ cyclicShiftThetaHJSeg₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJB₁_eq_HJL₁₁₇_cut (R R' S S' : B) : cyclicShiftThetaHJB₁ R R' S S' = cyclicShiftThetaHJL₁₁₇ R R' S S' := by
  rw [thetaHJB₁_eq_HJL₁₁₇]

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₃₆ (R R' S S' : B) := whiskerLeftIso _ ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm) ≪≫ whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₃₆x (R R' S S' : B) := whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) _ ≪≫ whiskerLeftIso _ ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm)

theorem thetaHJPair₃₆_eq (R R' S S' : B) : cyclicShiftThetaHJPair₃₆ R R' S S' = cyclicShiftThetaHJPair₃₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The junction with r1, r2, after SL-mid, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₁g (R R' S S' : B) :
    assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₃₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₇₇_eq_HJF₇₁g (R R' S S' : B) : cyclicShiftThetaHJSeg₇₇ R R' S S' = cyclicShiftThetaHJF₇₁g R R' S S' := by
  unfold cyclicShiftThetaHJSeg₇₇ cyclicShiftThetaHJF₇₁g cyclicShiftThetaHJPair₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, after SL-mid, reduction step 1. -/
def cyclicShiftThetaHJF₇₁ (R R' S S' : B) :
    assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₃₆x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₁g_eq_HJF₇₁ (R R' S S' : B) : cyclicShiftThetaHJF₇₁g R R' S S' = cyclicShiftThetaHJF₇₁ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₁g cyclicShiftThetaHJF₇₁
  rw [thetaHJPair₃₆_eq]

theorem thetaHJSeg₇₇_eq_HJF₇₁_d (R R' S S' : B) : cyclicShiftThetaHJSeg₇₇ R R' S S' = cyclicShiftThetaHJF₇₁ R R' S S' := by
  rw [thetaHJSeg₇₇_eq_HJF₇₁g, thetaHJF₇₁g_eq_HJF₇₁]

/-- `HJL₁₁₇` with `HJSeg₇₇` replaced by `HJF₇₁`. -/
def cyclicShiftThetaHJD₁₆₄ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHJF₇₁ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₇₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJL₁₁₇_eq_HJD₁₆₄ (R R' S S' : B) : cyclicShiftThetaHJL₁₁₇ R R' S S' = cyclicShiftThetaHJD₁₆₄ R R' S S' := by
  unfold cyclicShiftThetaHJL₁₁₇ cyclicShiftThetaHJD₁₆₄
  rw [thetaHJSeg₇₇_eq_HJF₇₁_d]

theorem thetaHJB₁_eq_HJD₁₆₄_d (R R' S S' : B) : cyclicShiftThetaHJB₁ R R' S S' = cyclicShiftThetaHJD₁₆₄ R R' S S' := by
  rw [thetaHJB₁_eq_HJL₁₁₇_cut, thetaHJL₁₁₇_eq_HJD₁₆₄]

/-- `HJD₁₆₃` with `HJB₁` replaced by `HJD₁₆₄`. -/
def cyclicShiftThetaHJD₁₆₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJD₁₆₄ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₃_eq_HJD₁₆₅ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₃ R R' S S' = cyclicShiftThetaHJD₁₆₅ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₃ cyclicShiftThetaHJD₁₆₅
  rw [thetaHJB₁_eq_HJD₁₆₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₇₉ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (cyclicShiftThetaHJSeg₇₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HJSeg₇₈` cut into segments. -/
def cyclicShiftThetaHJL₁₁₈ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₇₉ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₇₈_eq_HJL₁₁₈ (R R' S S' : B) : cyclicShiftThetaHJSeg₇₈ R R' S S' = cyclicShiftThetaHJL₁₁₈ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₇₈ cyclicShiftThetaHJL₁₁₈ cyclicShiftThetaHJSeg₇₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₇₈_eq_HJL₁₁₈_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₇₈ R R' S S' = cyclicShiftThetaHJL₁₁₈ R R' S S' := by
  rw [thetaHJSeg₇₈_eq_HJL₁₁₈]

/-- `HJD₁₆₄` with `HJSeg₇₈` cut into segments. -/
def cyclicShiftThetaHJL₁₁₉ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftThetaHJF₇₁ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJL₁₁₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₄_eq_HJL₁₁₉ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₄ R R' S S' = cyclicShiftThetaHJL₁₁₉ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₄ cyclicShiftThetaHJL₁₁₉
  rw [thetaHJSeg₇₈_eq_HJL₁₁₈_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₃₇ (R R' S S' : B) := whiskerRightIso ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R))

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₃₇x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R)) ≪≫ whiskerRightIso ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm) _

theorem thetaHJPair₃₇_eq (R R' S S' : B) : cyclicShiftThetaHJPair₃₇ R R' S S' = cyclicShiftThetaHJPair₃₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The junction with r1, r2, after SL-mid, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₂g (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftThetaHJPair₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₇₉ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₁₁₉_eq_HJF₇₂g (R R' S S' : B) : cyclicShiftThetaHJL₁₁₉ R R' S S' = cyclicShiftThetaHJF₇₂g R R' S S' := by
  unfold cyclicShiftThetaHJL₁₁₉ cyclicShiftThetaHJF₇₂g cyclicShiftThetaHJF₇₁ cyclicShiftThetaHJPair₃₆x cyclicShiftThetaHJL₁₁₈ cyclicShiftThetaHJPair₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, after SL-mid, reduction step 1. -/
def cyclicShiftThetaHJF₇₂ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftThetaHJPair₃₇x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₇₉ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₂g_eq_HJF₇₂ (R R' S S' : B) : cyclicShiftThetaHJF₇₂g R R' S S' = cyclicShiftThetaHJF₇₂ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₂g cyclicShiftThetaHJF₇₂
  rw [thetaHJPair₃₇_eq]

theorem thetaHJD₁₆₄_eq_HJF₇₂_d (R R' S S' : B) : cyclicShiftThetaHJD₁₆₄ R R' S S' = cyclicShiftThetaHJF₇₂ R R' S S' := by
  rw [thetaHJD₁₆₄_eq_HJL₁₁₉, thetaHJL₁₁₉_eq_HJF₇₂g, thetaHJF₇₂g_eq_HJF₇₂]

/-- `HJD₁₆₅` with `HJD₁₆₄` replaced by `HJF₇₂`. -/
def cyclicShiftThetaHJD₁₆₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJF₇₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₅_eq_HJD₁₆₆ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₅ R R' S S' = cyclicShiftThetaHJD₁₆₆ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₅ cyclicShiftThetaHJD₁₆₆
  rw [thetaHJD₁₆₄_eq_HJF₇₂_d]

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₃₈ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm)) ≪≫ whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₃₈x (R R' S S' : B) := whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm))

theorem thetaHJPair₃₈_eq (R R' S S' : B) : cyclicShiftThetaHJPair₃₈ R R' S S' = cyclicShiftThetaHJPair₃₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The junction with r1, r2, after SL-mid, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₃g (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₈ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₇₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₇₂_eq_HJF₇₃g (R R' S S' : B) : cyclicShiftThetaHJF₇₂ R R' S S' = cyclicShiftThetaHJF₇₃g R R' S S' := by
  unfold cyclicShiftThetaHJF₇₂ cyclicShiftThetaHJF₇₃g cyclicShiftThetaHJPair₃₇x cyclicShiftThetaHJSeg₇₉ cyclicShiftThetaHJPair₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, after SL-mid, reduction step 1. -/
def cyclicShiftThetaHJF₇₃ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₈x R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₇₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₃g_eq_HJF₇₃ (R R' S S' : B) : cyclicShiftThetaHJF₇₃g R R' S S' = cyclicShiftThetaHJF₇₃ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₃g cyclicShiftThetaHJF₇₃
  rw [thetaHJPair₃₈_eq]

theorem thetaHJF₇₂_eq_HJF₇₃_d (R R' S S' : B) : cyclicShiftThetaHJF₇₂ R R' S S' = cyclicShiftThetaHJF₇₃ R R' S S' := by
  rw [thetaHJF₇₂_eq_HJF₇₃g, thetaHJF₇₃g_eq_HJF₇₃]

/-- `HJD₁₆₆` with `HJF₇₂` replaced by `HJF₇₃`. -/
def cyclicShiftThetaHJD₁₆₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJF₇₃ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₆_eq_HJD₁₆₇ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₆ R R' S S' = cyclicShiftThetaHJD₁₆₇ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₆ cyclicShiftThetaHJD₁₆₇
  rw [thetaHJF₇₂_eq_HJF₇₃_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₀ (R R' S S' : B) :
    (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≅
      assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R))) (whiskerRightIso (assocCounit S (R' ⊗ S') R) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    cyclicShiftThetaHJSeg₆₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HJSeg₇₅` cut into segments. -/
def cyclicShiftThetaHJL₁₂₀ (R R' S S' : B) :
    (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ assocInv S (S' ⊗ R') R ≅
      assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso (assocNat (𝟙 S) (braid R' S') (𝟙 R)) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    cyclicShiftThetaHJSeg₈₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₇₅_eq_HJL₁₂₀ (R R' S S' : B) : cyclicShiftThetaHJSeg₇₅ R R' S S' = cyclicShiftThetaHJL₁₂₀ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₇₅ cyclicShiftThetaHJL₁₂₀ cyclicShiftThetaHJSeg₇₄ cyclicShiftThetaHJSeg₈₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₇₅_eq_HJL₁₂₀_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₇₅ R R' S S' = cyclicShiftThetaHJL₁₂₀ R R' S S' := by
  rw [thetaHJSeg₇₅_eq_HJL₁₂₀]

/-- `HJF₇₃` with `HJSeg₇₅` cut into segments. -/
def cyclicShiftThetaHJL₁₂₁ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₈x R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJL₁₂₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₃_eq_HJL₁₂₁ (R R' S S' : B) : cyclicShiftThetaHJF₇₃ R R' S S' = cyclicShiftThetaHJL₁₂₁ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₃ cyclicShiftThetaHJL₁₂₁
  rw [thetaHJSeg₇₅_eq_HJL₁₂₀_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₂₂ (R R' S S' : B) := ((assocNat (𝟙 S) (braid R' S') (𝟙 R)).symm) ≪≫ (assocNat (𝟙 S) (braid R' S') (𝟙 R))

theorem thetaHJPairC₂₂_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₂₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The junction with r1, r2, after SL-mid, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₄g (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso (cyclicShiftThetaHJPairC₂₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₈₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₁₂₁_eq_HJF₇₄g (R R' S S' : B) : cyclicShiftThetaHJL₁₂₁ R R' S S' = cyclicShiftThetaHJF₇₄g R R' S S' := by
  unfold cyclicShiftThetaHJL₁₂₁ cyclicShiftThetaHJF₇₄g cyclicShiftThetaHJPair₃₈x cyclicShiftThetaHJL₁₂₀ cyclicShiftThetaHJPairC₂₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, after SL-mid, reduction step 1. -/
def cyclicShiftThetaHJF₇₄ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso (Iso.refl (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₈₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₄g_eq_HJF₇₄ (R R' S S' : B) : cyclicShiftThetaHJF₇₄g R R' S S' = cyclicShiftThetaHJF₇₄ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₄g cyclicShiftThetaHJF₇₄
  rw [thetaHJPairC₂₂_eq]

theorem thetaHJF₇₃_eq_HJF₇₄_d (R R' S S' : B) : cyclicShiftThetaHJF₇₃ R R' S S' = cyclicShiftThetaHJF₇₄ R R' S S' := by
  rw [thetaHJF₇₃_eq_HJL₁₂₁, thetaHJL₁₂₁_eq_HJF₇₄g, thetaHJF₇₄g_eq_HJF₇₄]

/-- `HJD₁₆₇` with `HJF₇₃` replaced by `HJF₇₄`. -/
def cyclicShiftThetaHJD₁₆₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJF₇₄ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₇_eq_HJD₁₆₈ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₇ R R' S S' = cyclicShiftThetaHJD₁₆₈ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₇ cyclicShiftThetaHJD₁₆₈
  rw [thetaHJF₇₃_eq_HJF₇₄_d]

/-- The junction with r1, r2, after SL-mid, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₅g (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (assocUnit S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (assocNat (𝟙 S) (braid S' R') (𝟙 R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₈₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₇₄_eq_HJF₇₅g (R R' S S' : B) : cyclicShiftThetaHJF₇₄ R R' S S' = cyclicShiftThetaHJF₇₅g R R' S S' := by
  unfold cyclicShiftThetaHJF₇₄ cyclicShiftThetaHJF₇₅g vmate
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, after SL-mid, reduction step 2. -/
def cyclicShiftThetaHJF₇₅ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (assocNat (𝟙 S) (braid S' R') (𝟙 R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftThetaHJSeg₈₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₅g_eq_HJF₇₅ (R R' S S' : B) : cyclicShiftThetaHJF₇₅g R R' S S' = cyclicShiftThetaHJF₇₅ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₅g cyclicShiftThetaHJF₇₅
  rw [show whiskerRightIso (assocUnit S (R' ⊗ S') R) (assoc S (R' ⊗ S') R) = λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit S (R' ⊗ S') R) (assocCounit S (R' ⊗ S') R) (assocUnit_assocCounit_left S (R' ⊗ S') R)]

theorem thetaHJF₇₄_eq_HJF₇₅_d (R R' S S' : B) : cyclicShiftThetaHJF₇₄ R R' S S' = cyclicShiftThetaHJF₇₅ R R' S S' := by
  rw [thetaHJF₇₄_eq_HJF₇₅g, thetaHJF₇₅g_eq_HJF₇₅]

/-- `HJD₁₆₈` with `HJF₇₄` replaced by `HJF₇₅`. -/
def cyclicShiftThetaHJD₁₆₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJF₇₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₈_eq_HJD₁₆₉ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₈ R R' S S' = cyclicShiftThetaHJD₁₆₉ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₈ cyclicShiftThetaHJD₁₆₉
  rw [thetaHJF₇₄_eq_HJF₇₅_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₁ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJSeg₇₆ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₂ (R R' S S' : B) :
    assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (S' ⊗ R') R) (whiskerRightIso (assocNat (𝟙 S) (braid S' R') (𝟙 R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₃ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (cyclicShiftThetaHJSeg₈₀ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HJF₇₅` cut into segments. -/
def cyclicShiftThetaHJL₁₂₂ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₈₁ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftThetaHJSeg₈₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₇₅_eq_HJL₁₂₂ (R R' S S' : B) : cyclicShiftThetaHJF₇₅ R R' S S' = cyclicShiftThetaHJL₁₂₂ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₅ cyclicShiftThetaHJL₁₂₂ cyclicShiftThetaHJSeg₈₁ cyclicShiftThetaHJSeg₈₂ cyclicShiftThetaHJSeg₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₇₅_eq_HJL₁₂₂_cut (R R' S S' : B) : cyclicShiftThetaHJF₇₅ R R' S S' = cyclicShiftThetaHJL₁₂₂ R R' S S' := by
  rw [thetaHJF₇₅_eq_HJL₁₂₂]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₄ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    assocUnit S (S' ⊗ R') R ≪⊗≫
    whiskerLeftIso (assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HJSeg₇₆` cut into segments. -/
def cyclicShiftThetaHJL₁₂₃ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJSeg₈₄ R R' S S' ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₇₆_eq_HJL₁₂₃ (R R' S S' : B) : cyclicShiftThetaHJSeg₇₆ R R' S S' = cyclicShiftThetaHJL₁₂₃ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₇₆ cyclicShiftThetaHJL₁₂₃ cyclicShiftThetaHJSeg₈₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₇₆_eq_HJL₁₂₃_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₇₆ R R' S S' = cyclicShiftThetaHJL₁₂₃ R R' S S' := by
  rw [thetaHJSeg₇₆_eq_HJL₁₂₃]

/-- `HJSeg₈₁` with `HJSeg₇₆` cut into segments. -/
def cyclicShiftThetaHJL₁₂₄ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJL₁₂₃ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHJSeg₈₁_eq_HJL₁₂₄ (R R' S S' : B) : cyclicShiftThetaHJSeg₈₁ R R' S S' = cyclicShiftThetaHJL₁₂₄ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₈₁ cyclicShiftThetaHJL₁₂₄
  rw [thetaHJSeg₇₆_eq_HJL₁₂₃_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₃₉ (R R' S S' : B) := whiskerRightIso ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) _ ≪≫ whiskerLeftIso _ ((assocCounit S (R' ⊗ S') R).symm)

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₃₉x (R R' S S' : B) := whiskerLeftIso _ ((assocCounit S (R' ⊗ S') R).symm) ≪≫ whiskerRightIso ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) _

theorem thetaHJPair₃₉_eq (R R' S S' : B) : cyclicShiftThetaHJPair₃₉ R R' S S' = cyclicShiftThetaHJPair₃₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The junction with r1, r2, after SL-mid, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₆g (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJSeg₈₄ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₉ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₁₂₄_eq_HJF₇₆g (R R' S S' : B) : cyclicShiftThetaHJL₁₂₄ R R' S S' = cyclicShiftThetaHJF₇₆g R R' S S' := by
  unfold cyclicShiftThetaHJL₁₂₄ cyclicShiftThetaHJF₇₆g cyclicShiftThetaHJL₁₂₃ cyclicShiftThetaHJPair₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, after SL-mid, reduction step 2. -/
def cyclicShiftThetaHJF₇₆ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJSeg₈₄ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₉x R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₇₆g_eq_HJF₇₆ (R R' S S' : B) : cyclicShiftThetaHJF₇₆g R R' S S' = cyclicShiftThetaHJF₇₆ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₆g cyclicShiftThetaHJF₇₆
  rw [thetaHJPair₃₉_eq]

theorem thetaHJSeg₈₁_eq_HJF₇₆_d (R R' S S' : B) : cyclicShiftThetaHJSeg₈₁ R R' S S' = cyclicShiftThetaHJF₇₆ R R' S S' := by
  rw [thetaHJSeg₈₁_eq_HJL₁₂₄, thetaHJL₁₂₄_eq_HJF₇₆g, thetaHJF₇₆g_eq_HJF₇₆]

/-- `HJL₁₂₂` with `HJSeg₈₁` replaced by `HJF₇₆`. -/
def cyclicShiftThetaHJD₁₇₀ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJF₇₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftThetaHJSeg₈₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHJL₁₂₂_eq_HJD₁₇₀ (R R' S S' : B) : cyclicShiftThetaHJL₁₂₂ R R' S S' = cyclicShiftThetaHJD₁₇₀ R R' S S' := by
  unfold cyclicShiftThetaHJL₁₂₂ cyclicShiftThetaHJD₁₇₀
  rw [thetaHJSeg₈₁_eq_HJF₇₆_d]

theorem thetaHJF₇₅_eq_HJD₁₇₀_d (R R' S S' : B) : cyclicShiftThetaHJF₇₅ R R' S S' = cyclicShiftThetaHJD₁₇₀ R R' S S' := by
  rw [thetaHJF₇₅_eq_HJL₁₂₂_cut, thetaHJL₁₂₂_eq_HJD₁₇₀]

/-- `HJD₁₆₉` with `HJF₇₅` replaced by `HJD₁₇₀`. -/
def cyclicShiftThetaHJD₁₇₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHJD₁₇₀ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (Iso.refl (𝟙 _)) (braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆₉_eq_HJD₁₇₁ (R R' S S' : B) : cyclicShiftThetaHJD₁₆₉ R R' S S' = cyclicShiftThetaHJD₁₇₁ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆₉ cyclicShiftThetaHJD₁₇₁
  rw [thetaHJF₇₅_eq_HJD₁₇₀_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₅ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJSeg₈₄ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R))) (whiskerRightIso ((assocCounit S (R' ⊗ S') R).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HJF₇₆` cut into segments. -/
def cyclicShiftThetaHJL₁₂₅ (R R' S S' : B) :
    𝟙 ((S ⊗ (S' ⊗ R')) ⊗ R) ≅
      ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJSeg₈₅ R R' S S' ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₇₆_eq_HJL₁₂₅ (R R' S S' : B) : cyclicShiftThetaHJF₇₆ R R' S S' = cyclicShiftThetaHJL₁₂₅ R R' S S' := by
  unfold cyclicShiftThetaHJF₇₆ cyclicShiftThetaHJL₁₂₅ cyclicShiftThetaHJPair₃₉x cyclicShiftThetaHJSeg₈₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₇₆_eq_HJL₁₂₅_cut (R R' S S' : B) : cyclicShiftThetaHJF₇₆ R R' S S' = cyclicShiftThetaHJL₁₂₅ R R' S S' := by
  rw [thetaHJF₇₆_eq_HJL₁₂₅]

/-- `HJD₁₇₀` with `HJF₇₆` cut into segments. -/
def cyclicShiftThetaHJL₁₂₆ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJL₁₂₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftThetaHJSeg₈₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₇₀_eq_HJL₁₂₆ (R R' S S' : B) : cyclicShiftThetaHJD₁₇₀ R R' S S' = cyclicShiftThetaHJL₁₂₆ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₇₀ cyclicShiftThetaHJL₁₂₆
  rw [thetaHJF₇₆_eq_HJL₁₂₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈₆ (R R' S S' : B) :
    assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    Iso.refl _

/-- `HJSeg₈₂` cut into segments. -/
def cyclicShiftThetaHJL₁₂₇ (R R' S S' : B) :
    assocInv S (S' ⊗ R') R ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (S' ⊗ R') R) (whiskerRightIso (assocNat (𝟙 S) (braid S' R') (𝟙 R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₈₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₈₂_eq_HJL₁₂₇ (R R' S S' : B) : cyclicShiftThetaHJSeg₈₂ R R' S S' = cyclicShiftThetaHJL₁₂₇ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₈₂ cyclicShiftThetaHJL₁₂₇ cyclicShiftThetaHJSeg₈₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₈₂_eq_HJL₁₂₇_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₈₂ R R' S S' = cyclicShiftThetaHJL₁₂₇ R R' S S' := by
  rw [thetaHJSeg₈₂_eq_HJL₁₂₇]

/-- `HJD₁₇₀` with `HJSeg₈₂` cut into segments. -/
def cyclicShiftThetaHJL₁₂₈ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJL₁₂₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftThetaHJL₁₂₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHJL₁₂₆_eq_HJL₁₂₈ (R R' S S' : B) : cyclicShiftThetaHJL₁₂₆ R R' S S' = cyclicShiftThetaHJL₁₂₈ R R' S S' := by
  unfold cyclicShiftThetaHJL₁₂₆ cyclicShiftThetaHJL₁₂₈
  rw [thetaHJSeg₈₂_eq_HJL₁₂₇_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₂₃ (R R' S S' : B) := ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) ≪≫ (assocNat (𝟙 S) (braid S' R') (𝟙 R))

theorem thetaHJPairC₂₃_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₂₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The junction with r1, r2, after SL-mid, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₇₇g (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJSeg₈₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftThetaHJPairC₂₃ R R' S S') (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftThetaHJSeg₈₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
