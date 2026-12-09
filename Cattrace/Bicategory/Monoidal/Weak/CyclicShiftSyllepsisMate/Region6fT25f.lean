import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT25e

/-!
# Region 6f, Θ-half, Stage 3, part 25 — the junction of the head with r1, r2 of `cyclicShiftReduce₀` — part 6 of 11

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, after H4). The canonical reduction is peeled off the head from the left: the chain `cyclicShiftThetaHJ₀ = Step2⁻¹ ≪≫ Step1⁻¹ ≪≫ HeadG₁` on `Word₀₂` (HeadG₁ = `D₀ ≪≫ HeadΘ₁₀` after H1–H4, Region6fT24b) is reduced to `cyclicShiftThetaHeadG₂`. Steps: `a•`'s naturality cells are read as vertical mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`), kills written `whiskerRightEquivCounit η.symm W` as inverse whiskered units (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`); the frames are opened into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) and the automatic reducer cancels r1's frame `cyclicShiftFrameA` (`pentVar₃ S R' R S'`) against the head's P-brick frame, `HexToHalfLeft⁻¹`, Φ_m, Φ_R (both pentagonators `pentagonator S R' R S'`, `pentagonator S R' S' R` cancel); the inverse of r2's kill in the slot `(S ⊗ −) ⊗ R` is rewritten by SL-mid (`whiskerEquivCounit_mid_eq S (syllepsis S' R') R`, Region6fT20g) into the inverse of the head's kill in the slot `S ⊗ (− ⊗ R)` and two naturalities of `a`, which cancel; then r1's Yang–Baxter cell `tensorLeftIso₆₆ S (breenFramedIsoMirror R S' R').symm` cancels the head's. Every step is a named equation between explicit chains, written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h5.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting). Result: `dressing₀_headΘ₁₀_eq₂ : D₀ ≪≫ HeadΘ₁₀ = Step1 ≪≫ Step2 ≪≫ cyclicShiftThetaHeadG₂`.

This module:
* reduction step 14: cancel (assocCounit S (R' ⊗ R) S').symm with step 26 (right, 3 runs)
* reduction step 15: exchange blocks [20,25) and [25,27) to enable a cancellation
* reduction step 16: slide assocUnit S (R' ⊗ S') R after, then cancel; cancel (assocCounit S (R' ⊗ S') R).symm with step 27 (right, 1 runs)
* reduction step 17: exchange blocks [14,20) and [20,24) to enable a cancellation
* reduction step 18: slide assocUnit (S ⊗ R') S' R after, then cancel; cancel (assocCounit (S ⊗ R') S' R).symm with step 24 (right, 1 runs)

Continued in Region6fT25g.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₃₉ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftThetaHJSeg₂₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJPair₁₈x R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₃₇ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HJF₃₉` cut into segments. -/
def cyclicShiftThetaHJL₆₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₄₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₃₉_eq_HJL₆₂ (R R' S S' : B) : cyclicShiftThetaHJF₃₉ R R' S S' = cyclicShiftThetaHJL₆₂ R R' S S' := by
  unfold cyclicShiftThetaHJF₃₉ cyclicShiftThetaHJL₆₂ cyclicShiftThetaHJSeg₄₂ cyclicShiftThetaHJSeg₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₃₉_eq_HJL₆₂_cut (R R' S S' : B) : cyclicShiftThetaHJF₃₉ R R' S S' = cyclicShiftThetaHJL₆₂ R R' S S' := by
  rw [thetaHJF₃₉_eq_HJL₆₂]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJF₂₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HJSeg₃₇` cut into segments. -/
def cyclicShiftThetaHJL₆₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (assocCounit S (R' ⊗ R) S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₄₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₃₇_eq_HJL₆₃ (R R' S S' : B) : cyclicShiftThetaHJSeg₃₇ R R' S S' = cyclicShiftThetaHJL₆₃ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₃₇ cyclicShiftThetaHJL₆₃ cyclicShiftThetaHJSeg₃₆ cyclicShiftThetaHJSeg₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₃₇_eq_HJL₆₃_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₃₇ R R' S S' = cyclicShiftThetaHJL₆₃ R R' S S' := by
  rw [thetaHJSeg₃₇_eq_HJL₆₃]

/-- `HJSeg₄₃` with `HJSeg₃₇` cut into segments. -/
def cyclicShiftThetaHJL₆₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJPair₁₈x R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJL₆₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJSeg₄₃_eq_HJL₆₄ (R R' S S' : B) : cyclicShiftThetaHJSeg₄₃ R R' S S' = cyclicShiftThetaHJL₆₄ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₄₃ cyclicShiftThetaHJL₆₄
  rw [thetaHJSeg₃₇_eq_HJL₆₃_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₁₃ (R R' S S' : B) := ((assocCounit S (R' ⊗ R) S').symm) ≪≫ (assocCounit S (R' ⊗ R) S')

theorem thetaHJPairC₁₃_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₁₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The junction with r1, r2, reduction step 14 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₀g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₂₈ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJPairC₁₃ R R' S S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₄₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₆₄_eq_HJF₄₀g (R R' S S' : B) : cyclicShiftThetaHJL₆₄ R R' S S' = cyclicShiftThetaHJF₄₀g R R' S S' := by
  unfold cyclicShiftThetaHJL₆₄ cyclicShiftThetaHJF₄₀g cyclicShiftThetaHJPair₁₈x cyclicShiftThetaHJL₆₃ cyclicShiftThetaHJPairC₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 14. -/
def cyclicShiftThetaHJF₄₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₂₈ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJSeg₄₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₀g_eq_HJF₄₀ (R R' S S' : B) : cyclicShiftThetaHJF₄₀g R R' S S' = cyclicShiftThetaHJF₄₀ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₀g cyclicShiftThetaHJF₄₀
  rw [thetaHJPairC₁₃_eq]

theorem thetaHJSeg₄₃_eq_HJF₄₀_d (R R' S S' : B) : cyclicShiftThetaHJSeg₄₃ R R' S S' = cyclicShiftThetaHJF₄₀ R R' S S' := by
  rw [thetaHJSeg₄₃_eq_HJL₆₄, thetaHJL₆₄_eq_HJF₄₀g, thetaHJF₄₀g_eq_HJF₄₀]

/-- `HJL₆₂` with `HJSeg₄₃` replaced by `HJF₄₀`. -/
def cyclicShiftThetaHJD₁₃₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJF₄₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJL₆₂_eq_HJD₁₃₈ (R R' S S' : B) : cyclicShiftThetaHJL₆₂ R R' S S' = cyclicShiftThetaHJD₁₃₈ R R' S S' := by
  unfold cyclicShiftThetaHJL₆₂ cyclicShiftThetaHJD₁₃₈
  rw [thetaHJSeg₄₃_eq_HJF₄₀_d]

/-- `HJF₂₄` cut into segments. -/
def cyclicShiftThetaHJL₆₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (assocCounit S (R' ⊗ S') R) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₂₄_eq_HJL₆₅ (R R' S S' : B) : cyclicShiftThetaHJF₂₄ R R' S S' = cyclicShiftThetaHJL₆₅ R R' S S' := by
  unfold cyclicShiftThetaHJF₂₄ cyclicShiftThetaHJL₆₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₂₄_eq_HJL₆₅_cut (R R' S S' : B) : cyclicShiftThetaHJF₂₄ R R' S S' = cyclicShiftThetaHJL₆₅ R R' S S' := by
  rw [thetaHJF₂₄_eq_HJL₆₅]

/-- `HJSeg₄₄` with `HJF₂₄` cut into segments. -/
def cyclicShiftThetaHJL₆₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJL₆₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJSeg₄₄_eq_HJL₆₆ (R R' S S' : B) : cyclicShiftThetaHJSeg₄₄ R R' S S' = cyclicShiftThetaHJL₆₆ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₄₄ cyclicShiftThetaHJL₆₆
  rw [thetaHJF₂₄_eq_HJL₆₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (assocCounit S (R' ⊗ S') R) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ≪⊗≫
    cyclicShiftThetaHGSeg₁₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HJSeg₄₄` cut into segments. -/
def cyclicShiftThetaHJL₆₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₆₆_eq_HJL₆₇ (R R' S S' : B) : cyclicShiftThetaHJL₆₆ R R' S S' = cyclicShiftThetaHJL₆₇ R R' S S' := by
  unfold cyclicShiftThetaHJL₆₆ cyclicShiftThetaHJL₆₇ cyclicShiftThetaHJL₆₅ cyclicShiftThetaHJSeg₄₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₄₄_eq_HJL₆₇_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₄₄ R R' S S' = cyclicShiftThetaHJL₆₇ R R' S S' := by
  rw [thetaHJSeg₄₄_eq_HJL₆₆, thetaHJL₆₆_eq_HJL₆₇]

/-- `HJF₄₀` with `HJSeg₄₄` cut into segments. -/
def cyclicShiftThetaHJL₆₈ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₂₈ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJL₆₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₀_eq_HJL₆₈ (R R' S S' : B) : cyclicShiftThetaHJF₄₀ R R' S S' = cyclicShiftThetaHJL₆₈ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₀ cyclicShiftThetaHJL₆₈
  rw [thetaHJSeg₄₄_eq_HJL₆₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₁₉ (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHJPair₉Y R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHJSeg₂₀ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₁₉x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪≫ whiskerRightIso (cyclicShiftThetaHJPair₉Y R R' S S') _

theorem thetaHJPair₁₉_eq (R R' S S' : B) : cyclicShiftThetaHJPair₁₉ R R' S S' = cyclicShiftThetaHJPair₁₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The junction with r1, r2, reduction step 15 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₁g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (pentRev S R' S' R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJPair₁₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₆₈_eq_HJF₄₁g (R R' S S' : B) : cyclicShiftThetaHJL₆₈ R R' S S' = cyclicShiftThetaHJF₄₁g R R' S S' := by
  unfold cyclicShiftThetaHJL₆₈ cyclicShiftThetaHJF₄₁g cyclicShiftThetaHJSeg₂₈ cyclicShiftThetaHJL₆₇ cyclicShiftThetaHJPair₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 15. -/
def cyclicShiftThetaHJF₄₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (pentRev S R' S' R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJPair₁₉x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₁g_eq_HJF₄₁ (R R' S S' : B) : cyclicShiftThetaHJF₄₁g R R' S S' = cyclicShiftThetaHJF₄₁ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₁g cyclicShiftThetaHJF₄₁
  rw [thetaHJPair₁₉_eq]

theorem thetaHJF₄₀_eq_HJF₄₁_d (R R' S S' : B) : cyclicShiftThetaHJF₄₀ R R' S S' = cyclicShiftThetaHJF₄₁ R R' S S' := by
  rw [thetaHJF₄₀_eq_HJL₆₈, thetaHJL₆₈_eq_HJF₄₁g, thetaHJF₄₁g_eq_HJF₄₁]

/-- `HJD₁₃₈` with `HJF₄₀` replaced by `HJF₄₁`. -/
def cyclicShiftThetaHJD₁₃₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJF₄₁ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₃₈_eq_HJD₁₃₉ (R R' S S' : B) : cyclicShiftThetaHJD₁₃₈ R R' S S' = cyclicShiftThetaHJD₁₃₉ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₃₈ cyclicShiftThetaHJD₁₃₉
  rw [thetaHJF₄₀_eq_HJF₄₁_d]

/-- The junction with r1, r2, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₂g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (pentRev S R' S' R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (assocUnit S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R) (whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (assocCounit S R' (S' ⊗ R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₄₁_eq_HJF₄₂g (R R' S S' : B) : cyclicShiftThetaHJF₄₁ R R' S S' = cyclicShiftThetaHJF₄₂g R R' S S' := by
  unfold cyclicShiftThetaHJF₄₁ cyclicShiftThetaHJF₄₂g cyclicShiftThetaHJPair₁₉x cyclicShiftThetaHJPair₉Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 16. -/
def cyclicShiftThetaHJF₄₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (pentRev S R' S' R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R) (whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (assocCounit S R' (S' ⊗ R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₂g_eq_HJF₄₂ (R R' S S' : B) : cyclicShiftThetaHJF₄₂g R R' S S' = cyclicShiftThetaHJF₄₂ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₂g cyclicShiftThetaHJF₄₂
  rw [show whiskerRightIso (assocUnit S (R' ⊗ S') R) (assoc S (R' ⊗ S') R) = λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit S (R' ⊗ S') R) (assocCounit S (R' ⊗ S') R) (assocUnit_assocCounit_left S (R' ⊗ S') R)]

theorem thetaHJF₄₁_eq_HJF₄₂_d (R R' S S' : B) : cyclicShiftThetaHJF₄₁ R R' S S' = cyclicShiftThetaHJF₄₂ R R' S S' := by
  rw [thetaHJF₄₁_eq_HJF₄₂g, thetaHJF₄₂g_eq_HJF₄₂]

/-- `HJD₁₃₉` with `HJF₄₁` replaced by `HJF₄₂`. -/
def cyclicShiftThetaHJD₁₄₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJF₄₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₃₉_eq_HJD₁₄₀ (R R' S S' : B) : cyclicShiftThetaHJD₁₃₉ R R' S S' = cyclicShiftThetaHJD₁₄₀ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₃₉ cyclicShiftThetaHJD₁₄₀
  rw [thetaHJF₄₁_eq_HJF₄₂_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentRev S R' S' R) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₇ (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) (λ_ (assoc S (R' ⊗ S') R) ≪≫ (ρ_ (assoc S (R' ⊗ S') R)).symm ≪≫ whiskerLeftIso (assoc S (R' ⊗ S') R) ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (α_ (assoc S (R' ⊗ S') R) (assocInv S (R' ⊗ S') R) (assoc S (R' ⊗ S') R)).symm) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R) (whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (assocCounit S R' (S' ⊗ R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HJF₄₂` cut into segments. -/
def cyclicShiftThetaHJL₆₉ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJSeg₄₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₄₇ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₄₂_eq_HJL₆₉ (R R' S S' : B) : cyclicShiftThetaHJF₄₂ R R' S S' = cyclicShiftThetaHJL₆₉ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₂ cyclicShiftThetaHJL₆₉ cyclicShiftThetaHJSeg₄₆ cyclicShiftThetaHJSeg₄₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₄₂_eq_HJL₆₉_cut (R R' S S' : B) : cyclicShiftThetaHJF₄₂ R R' S S' = cyclicShiftThetaHJL₆₉ R R' S S' := by
  rw [thetaHJF₄₂_eq_HJL₆₉]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHJPair₂₀Y (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerLeftEquivUnit S (assocUnit R' S' R)) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R) (whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R))) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R))) ≪⊗≫
    whiskerRightIso (assocCounit S R' (S' ⊗ R)) ((𝟙 S ⊗ₘ assocInv R' S' R)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₂₀ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit S (R' ⊗ S') R).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHJPair₂₀Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₂₀x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHJPair₂₀Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit S (R' ⊗ S') R).symm)

theorem thetaHJPair₂₀_eq (R R' S S' : B) : cyclicShiftThetaHJPair₂₀ R R' S S' = cyclicShiftThetaHJPair₂₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The junction with r1, r2, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₃g (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₂₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₄₇_eq_HJF₄₃g (R R' S S' : B) : cyclicShiftThetaHJSeg₄₇ R R' S S' = cyclicShiftThetaHJF₄₃g R R' S S' := by
  unfold cyclicShiftThetaHJSeg₄₇ cyclicShiftThetaHJF₄₃g cyclicShiftThetaHJPair₂₀ cyclicShiftThetaHJPair₂₀Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 16. -/
def cyclicShiftThetaHJF₄₃ (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ assoc S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₂₀x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₃g_eq_HJF₄₃ (R R' S S' : B) : cyclicShiftThetaHJF₄₃g R R' S S' = cyclicShiftThetaHJF₄₃ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₃g cyclicShiftThetaHJF₄₃
  rw [thetaHJPair₂₀_eq]

theorem thetaHJSeg₄₇_eq_HJF₄₃_d (R R' S S' : B) : cyclicShiftThetaHJSeg₄₇ R R' S S' = cyclicShiftThetaHJF₄₃ R R' S S' := by
  rw [thetaHJSeg₄₇_eq_HJF₄₃g, thetaHJF₄₃g_eq_HJF₄₃]

/-- `HJL₆₉` with `HJSeg₄₇` replaced by `HJF₄₃`. -/
def cyclicShiftThetaHJD₁₄₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJSeg₄₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJF₄₃ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₅ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJL₆₉_eq_HJD₁₄₁ (R R' S S' : B) : cyclicShiftThetaHJL₆₉ R R' S S' = cyclicShiftThetaHJD₁₄₁ R R' S S' := by
  unfold cyclicShiftThetaHJL₆₉ cyclicShiftThetaHJD₁₄₁
  rw [thetaHJSeg₄₇_eq_HJF₄₃_d]

theorem thetaHJF₄₂_eq_HJD₁₄₁_d (R R' S S' : B) : cyclicShiftThetaHJF₄₂ R R' S S' = cyclicShiftThetaHJD₁₄₁ R R' S S' := by
  rw [thetaHJF₄₂_eq_HJL₆₉_cut, thetaHJL₆₉_eq_HJD₁₄₁]

/-- `HJD₁₄₀` with `HJF₄₂` replaced by `HJD₁₄₁`. -/
def cyclicShiftThetaHJD₁₄₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJD₁₄₁ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄₀_eq_HJD₁₄₂ (R R' S S' : B) : cyclicShiftThetaHJD₁₄₀ R R' S S' = cyclicShiftThetaHJD₁₄₂ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₀ cyclicShiftThetaHJD₁₄₂
  rw [thetaHJF₄₂_eq_HJD₁₄₁_d]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₁₄ (R R' S S' : B) := ((assocCounit S (R' ⊗ S') R).symm) ≪≫ (assocCounit S (R' ⊗ S') R)

theorem thetaHJPairC₁₄_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₁₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The junction with r1, r2, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₄g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJSeg₄₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJPair₂₀Y R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (cyclicShiftThetaHJPairC₁₄ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJD₁₄₁_eq_HJF₄₄g (R R' S S' : B) : cyclicShiftThetaHJD₁₄₁ R R' S S' = cyclicShiftThetaHJF₄₄g R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₁ cyclicShiftThetaHJF₄₄g cyclicShiftThetaHJF₄₃ cyclicShiftThetaHJPair₂₀x cyclicShiftThetaHJSeg₄₅ cyclicShiftThetaHJPairC₁₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 16. -/
def cyclicShiftThetaHJF₄₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJSeg₄₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJPair₂₀Y R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₄g_eq_HJF₄₄ (R R' S S' : B) : cyclicShiftThetaHJF₄₄g R R' S S' = cyclicShiftThetaHJF₄₄ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₄g cyclicShiftThetaHJF₄₄
  rw [thetaHJPairC₁₄_eq]

theorem thetaHJD₁₄₁_eq_HJF₄₄_d (R R' S S' : B) : cyclicShiftThetaHJD₁₄₁ R R' S S' = cyclicShiftThetaHJF₄₄ R R' S S' := by
  rw [thetaHJD₁₄₁_eq_HJF₄₄g, thetaHJF₄₄g_eq_HJF₄₄]

/-- `HJD₁₄₂` with `HJD₁₄₁` replaced by `HJF₄₄`. -/
def cyclicShiftThetaHJD₁₄₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJF₄₄ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄₂_eq_HJD₁₄₃ (R R' S S' : B) : cyclicShiftThetaHJD₁₄₂ R R' S S' = cyclicShiftThetaHJD₁₄₃ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₂ cyclicShiftThetaHJD₁₄₃
  rw [thetaHJD₁₄₁_eq_HJF₄₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₈ (R R' S S' : B) :
    (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerLeftEquivUnit S (assocUnit R' S' R)) ≪⊗≫
    whiskerRightIso (pentagonator S R' S' R) ((𝟙 S ⊗ₘ assocInv R' S' R)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄₉ (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≅
      𝟙 (S ⊗ (R' ⊗ (S' ⊗ R))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R))) ≪⊗≫
    assocCounit S R' (S' ⊗ R) ≪⊗≫
    Iso.refl _

/-- `HJPair₂₀Y` cut into segments. -/
def cyclicShiftThetaHJL₇₀ (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R) (cyclicShiftThetaHJSeg₄₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₉ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJPair₂₀Y_eq_HJL₇₀ (R R' S S' : B) : cyclicShiftThetaHJPair₂₀Y R R' S S' = cyclicShiftThetaHJL₇₀ R R' S S' := by
  unfold cyclicShiftThetaHJPair₂₀Y cyclicShiftThetaHJL₇₀ cyclicShiftThetaHJSeg₄₈ cyclicShiftThetaHJSeg₄₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJPair₂₀Y_eq_HJL₇₀_cut (R R' S S' : B) : cyclicShiftThetaHJPair₂₀Y R R' S S' = cyclicShiftThetaHJL₇₀ R R' S S' := by
  rw [thetaHJPair₂₀Y_eq_HJL₇₀]

/-- `HJF₄₄` with `HJPair₂₀Y` cut into segments. -/
def cyclicShiftThetaHJL₇₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJSeg₄₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJL₇₀ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₄_eq_HJL₇₁ (R R' S S' : B) : cyclicShiftThetaHJF₄₄ R R' S S' = cyclicShiftThetaHJL₇₁ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₄ cyclicShiftThetaHJL₇₁
  rw [thetaHJPair₂₀Y_eq_HJL₇₀_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHJPair₂₁Y (R R' S S' : B) :
    (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJSeg₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₈ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₂₁ (R R' S S' : B) := whiskerRightIso (pentRev S R' S' R) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHJPair₂₁Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₂₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪≫ whiskerRightIso (pentRev S R' S' R) _

theorem thetaHJPair₂₁_eq (R R' S S' : B) : cyclicShiftThetaHJPair₂₁ R R' S S' = cyclicShiftThetaHJPair₂₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The junction with r1, r2, reduction step 17 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₅g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJPair₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₄₉ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₇₁_eq_HJF₄₅g (R R' S S' : B) : cyclicShiftThetaHJL₇₁ R R' S S' = cyclicShiftThetaHJF₄₅g R R' S S' := by
  unfold cyclicShiftThetaHJL₇₁ cyclicShiftThetaHJF₄₅g cyclicShiftThetaHJSeg₄₆ cyclicShiftThetaHJL₇₀ cyclicShiftThetaHJPair₂₁ cyclicShiftThetaHJPair₂₁Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 17. -/
def cyclicShiftThetaHJF₄₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJPair₂₁x R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₄₉ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₅g_eq_HJF₄₅ (R R' S S' : B) : cyclicShiftThetaHJF₄₅g R R' S S' = cyclicShiftThetaHJF₄₅ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₅g cyclicShiftThetaHJF₄₅
  rw [thetaHJPair₂₁_eq]

theorem thetaHJF₄₄_eq_HJF₄₅_d (R R' S S' : B) : cyclicShiftThetaHJF₄₄ R R' S S' = cyclicShiftThetaHJF₄₅ R R' S S' := by
  rw [thetaHJF₄₄_eq_HJL₇₁, thetaHJL₇₁_eq_HJF₄₅g, thetaHJF₄₅g_eq_HJF₄₅]

/-- `HJD₁₄₃` with `HJF₄₄` replaced by `HJF₄₅`. -/
def cyclicShiftThetaHJD₁₄₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJF₄₅ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄₃_eq_HJD₁₄₄ (R R' S S' : B) : cyclicShiftThetaHJD₁₄₃ R R' S S' = cyclicShiftThetaHJD₁₄₄ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₃ cyclicShiftThetaHJD₁₄₄
  rw [thetaHJF₄₄_eq_HJF₄₅_d]

/-- The junction with r1, r2, reduction step 18 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₆g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (assocUnit (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (whiskerRightIso (assocUnit S R' (S' ⊗ R)) (assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₄₉ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₄₅_eq_HJF₄₆g (R R' S S' : B) : cyclicShiftThetaHJF₄₅ R R' S S' = cyclicShiftThetaHJF₄₆g R R' S S' := by
  unfold cyclicShiftThetaHJF₄₅ cyclicShiftThetaHJF₄₆g cyclicShiftThetaHJPair₂₁x pentRev fullMate compUnit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 18. -/
def cyclicShiftThetaHJF₄₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc (S ⊗ R') S' R) ≪≫ (ρ_ (assoc (S ⊗ R') S' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ R') S' R) ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (α_ (assoc (S ⊗ R') S' R) (assocInv (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)).symm) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (whiskerRightIso (assocUnit S R' (S' ⊗ R)) (assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₄₉ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₆g_eq_HJF₄₆ (R R' S S' : B) : cyclicShiftThetaHJF₄₆g R R' S S' = cyclicShiftThetaHJF₄₆ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₆g cyclicShiftThetaHJF₄₆
  rw [show whiskerRightIso (assocUnit (S ⊗ R') S' R) (assoc (S ⊗ R') S' R) = λ_ (assoc (S ⊗ R') S' R) ≪≫ (ρ_ (assoc (S ⊗ R') S' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ R') S' R) ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (α_ (assoc (S ⊗ R') S' R) (assocInv (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S ⊗ R') S' R) (assocCounit (S ⊗ R') S' R) (assocUnit_assocCounit_left (S ⊗ R') S' R)]

theorem thetaHJF₄₅_eq_HJF₄₆_d (R R' S S' : B) : cyclicShiftThetaHJF₄₅ R R' S S' = cyclicShiftThetaHJF₄₆ R R' S S' := by
  rw [thetaHJF₄₅_eq_HJF₄₆g, thetaHJF₄₆g_eq_HJF₄₆]

/-- `HJD₁₄₄` with `HJF₄₅` replaced by `HJF₄₆`. -/
def cyclicShiftThetaHJD₁₄₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJF₄₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄₄_eq_HJD₁₄₅ (R R' S S' : B) : cyclicShiftThetaHJD₁₄₄ R R' S S' = cyclicShiftThetaHJD₁₄₅ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₄ cyclicShiftThetaHJD₁₄₅
  rw [thetaHJF₄₅_eq_HJF₄₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₅₀ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≅
      assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (λ_ (assoc (S ⊗ R') S' R) ≪≫ (ρ_ (assoc (S ⊗ R') S' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ R') S' R) ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (α_ (assoc (S ⊗ R') S' R) (assocInv (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (whiskerRightIso (assocUnit S R' (S' ⊗ R)) (assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₅₁ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₄₉ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ≪⊗≫
    cyclicShiftThetaHGSeg₁₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HJF₄₆` cut into segments. -/
def cyclicShiftThetaHJL₇₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJSeg₅₀ R R' S S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₅₁ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₄₆_eq_HJL₇₂ (R R' S S' : B) : cyclicShiftThetaHJF₄₆ R R' S S' = cyclicShiftThetaHJL₇₂ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₆ cyclicShiftThetaHJL₇₂ cyclicShiftThetaHJSeg₅₀ cyclicShiftThetaHJSeg₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJF₄₆_eq_HJL₇₂_cut (R R' S S' : B) : cyclicShiftThetaHJF₄₆ R R' S S' = cyclicShiftThetaHJL₇₂ R R' S S' := by
  rw [thetaHJF₄₆_eq_HJL₇₂]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHJPair₂₂Y (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≅
      assocInv S R' (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (assocUnit S R' (S' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R))) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₂₂ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S ⊗ R') S' R).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHJPair₂₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₂₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHJPair₂₂Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit (S ⊗ R') S' R).symm)

theorem thetaHJPair₂₂_eq (R R' S S' : B) : cyclicShiftThetaHJPair₂₂ R R' S S' = cyclicShiftThetaHJPair₂₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The junction with r1, r2, reduction step 18 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₇g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≅
      assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₂₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₅₀_eq_HJF₄₇g (R R' S S' : B) : cyclicShiftThetaHJSeg₅₀ R R' S S' = cyclicShiftThetaHJF₄₇g R R' S S' := by
  unfold cyclicShiftThetaHJSeg₅₀ cyclicShiftThetaHJF₄₇g cyclicShiftThetaHJPair₂₂ cyclicShiftThetaHJPair₂₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 18. -/
def cyclicShiftThetaHJF₄₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≅
      assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₂₂x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₄₇g_eq_HJF₄₇ (R R' S S' : B) : cyclicShiftThetaHJF₄₇g R R' S S' = cyclicShiftThetaHJF₄₇ R R' S S' := by
  unfold cyclicShiftThetaHJF₄₇g cyclicShiftThetaHJF₄₇
  rw [thetaHJPair₂₂_eq]

theorem thetaHJSeg₅₀_eq_HJF₄₇_d (R R' S S' : B) : cyclicShiftThetaHJSeg₅₀ R R' S S' = cyclicShiftThetaHJF₄₇ R R' S S' := by
  rw [thetaHJSeg₅₀_eq_HJF₄₇g, thetaHJF₄₇g_eq_HJF₄₇]

/-- `HJL₇₂` with `HJSeg₅₀` replaced by `HJF₄₇`. -/
def cyclicShiftThetaHJD₁₄₆ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJF₄₇ R R' S S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₅₁ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJL₇₂_eq_HJD₁₄₆ (R R' S S' : B) : cyclicShiftThetaHJL₇₂ R R' S S' = cyclicShiftThetaHJD₁₄₆ R R' S S' := by
  unfold cyclicShiftThetaHJL₇₂ cyclicShiftThetaHJD₁₄₆
  rw [thetaHJSeg₅₀_eq_HJF₄₇_d]

theorem thetaHJF₄₆_eq_HJD₁₄₆_d (R R' S S' : B) : cyclicShiftThetaHJF₄₆ R R' S S' = cyclicShiftThetaHJD₁₄₆ R R' S S' := by
  rw [thetaHJF₄₆_eq_HJL₇₂_cut, thetaHJL₇₂_eq_HJD₁₄₆]

/-- `HJD₁₄₅` with `HJF₄₆` replaced by `HJD₁₄₆`. -/
def cyclicShiftThetaHJD₁₄₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJD₁₄₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄₅_eq_HJD₁₄₇ (R R' S S' : B) : cyclicShiftThetaHJD₁₄₅ R R' S S' = cyclicShiftThetaHJD₁₄₇ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₅ cyclicShiftThetaHJD₁₄₇
  rw [thetaHJF₄₆_eq_HJD₁₄₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₅₂ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (assocCounit S R' (S' ⊗ R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ≪⊗≫
    cyclicShiftThetaHGSeg₁₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HJSeg₅₁` cut into segments. -/
def cyclicShiftThetaHJL₇₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ≪⊗≫
    cyclicShiftThetaHJSeg₅₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₅₁_eq_HJL₇₃ (R R' S S' : B) : cyclicShiftThetaHJSeg₅₁ R R' S S' = cyclicShiftThetaHJL₇₃ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₅₁ cyclicShiftThetaHJL₇₃ cyclicShiftThetaHJSeg₄₉ cyclicShiftThetaHJSeg₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₅₁_eq_HJL₇₃_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₅₁ R R' S S' = cyclicShiftThetaHJL₇₃ R R' S S' := by
  rw [thetaHJSeg₅₁_eq_HJL₇₃]

/-- `HJD₁₄₆` with `HJSeg₅₁` cut into segments. -/
def cyclicShiftThetaHJL₇₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJF₄₇ R R' S S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJL₇₃ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄₆_eq_HJL₇₄ (R R' S S' : B) : cyclicShiftThetaHJD₁₄₆ R R' S S' = cyclicShiftThetaHJL₇₄ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄₆ cyclicShiftThetaHJL₇₄
  rw [thetaHJSeg₅₁_eq_HJL₇₃_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₁₅ (R R' S S' : B) := ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (assocCounit (S ⊗ R') S' R)

theorem thetaHJPairC₁₅_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₁₅ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The junction with r1, r2, reduction step 18 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄₈g (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHJPair₂₁Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (whiskerRightIso (cyclicShiftThetaHJPair₂₂Y R R' S S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ assocInv S R' (S' ⊗ R)) (whiskerRightIso (cyclicShiftThetaHJPairC₁₅ R R' S S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₅₂ R R' S S') (assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
