import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT24b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate

/-!
# Region 6f, Θ-half, Stage 3, part 25 — the junction of the head with r1, r2 of `cyclicShiftReduce₀` — part 1 of 11

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, after H4). The canonical reduction is peeled off the head from the left: the chain `cyclicShiftThetaHJ₀ = Step2⁻¹ ≪≫ Step1⁻¹ ≪≫ HeadG₁` on `Word₀₂` (HeadG₁ = `D₀ ≪≫ HeadΘ₁₀` after H1–H4, Region6fT24b) is reduced to `cyclicShiftThetaHeadG₂`. Steps: `a•`'s naturality cells are read as vertical mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`), kills written `whiskerRightEquivCounit η.symm W` as inverse whiskered units (`whiskerRightEquivCounit_symm_eq`, `whiskerLeftEquivCounit_symm_eq`); the frames are opened into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) and the automatic reducer cancels r1's frame `cyclicShiftFrameA` (`pentVar₃ S R' R S'`) against the head's P-brick frame, `HexToHalfLeft⁻¹`, Φ_m, Φ_R (both pentagonators `pentagonator S R' R S'`, `pentagonator S R' S' R` cancel); the inverse of r2's kill in the slot `(S ⊗ −) ⊗ R` is rewritten by SL-mid (`whiskerEquivCounit_mid_eq S (syllepsis S' R') R`, Region6fT20g) into the inverse of the head's kill in the slot `S ⊗ (− ⊗ R)` and two naturalities of `a`, which cancel; then r1's Yang–Baxter cell `tensorLeftIso₆₆ S (breenFramedIsoMirror R S' R').symm` cancels the head's. Every step is a named equation between explicit chains, written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h5.py`; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting). Result: `dressing₀_headΘ₁₀_eq₂ : D₀ ≪≫ HeadΘ₁₀ = Step1 ≪≫ Step2 ≪≫ cyclicShiftThetaHeadG₂`.

This module:
* the chain `cyclicShiftThetaHJ₀` = `Step2⁻¹ ≪≫ Step1⁻¹ ≪≫ HeadG₁` on `Word₀₂`
* reduction step 1: cancel tensorIdLeft S R' (braid R S') with step 40 (right, 2 runs)
* reduction step 2: slide whiskerLeftEquivUnit S (assocUnit R' S' R) before, then cancel; cancel (whiskerLeftEquivCounit S (assocCounit R' S' R)).symm with step 51 (right, 0 runs)
* reduction step 3: slide whiskerLeftEquivUnit S (assocUnit R' R S') after, then cancel; cancel (whiskerLeftEquivCounit S (assocCounit R' R S')).symm with step 9 (right, 1 runs)

Continued in Region6fT25b.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `(Reduce₀Step2)⁻¹ ≪≫ (Reduce₀Step1)⁻¹ ≪≫ HeadG₁` as one chain on `Word₀₂`: the head of the Θ-half behind the first two steps of the canonical reduction. -/
def cyclicShiftThetaHJ₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    (cyclicShiftReduce₀Step2 R R' S S').symm ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₄ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- `Step2⁻¹ ≪≫ Step1⁻¹ ≪≫ HeadG₁` as the chain `cyclicShiftThetaHJ₀`. -/
theorem headJ_eq₀ (R R' S S' : B) :
    (cyclicShiftReduce₀Step2 R R' S S').symm ≪≫ (cyclicShiftReduce₀Step1 R R' S S').symm ≪≫ cyclicShiftThetaHeadG₁ R R' S S' = cyclicShiftThetaHJ₀ R R' S S' := by
  unfold cyclicShiftThetaHeadG₁ cyclicShiftThetaHJ₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `a•`'s naturality cell `assocInvNat (𝟙 S) (braid S' R') (𝟙 R)` read as the vertical mate of `a`'s — the cells of the step gathered. -/
def cyclicShiftThetaHJN₁g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso ((assocInvNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₄ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJ₀_eq_HJN₁g (R R' S S' : B) : cyclicShiftThetaHJ₀ R R' S S' = cyclicShiftThetaHJN₁g R R' S S' := by
  unfold cyclicShiftThetaHJ₀ cyclicShiftThetaHJN₁g cyclicShiftReduce₀Step2
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `a•`'s naturality cell `assocInvNat (𝟙 S) (braid S' R') (𝟙 R)` read as the vertical mate of `a`'s. -/
def cyclicShiftThetaHJN₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₄ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJN₁g_eq_HJN₁ (R R' S S' : B) : cyclicShiftThetaHJN₁g R R' S S' = cyclicShiftThetaHJN₁ R R' S S' := by
  unfold cyclicShiftThetaHJN₁g cyclicShiftThetaHJN₁
  rw [assocInvNat_symm_eq_vmate_weak (𝟙 S) (braid S' R') (𝟙 R)]

/-- `a•`'s naturality cell `assocInvNat (𝟙 S) (𝟙 R') (braid R S')` read as the vertical mate of `a`'s — the cells of the step gathered. -/
def cyclicShiftThetaHJN₂g (R R' S S' : B) :
    assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (pentRev S R' S' R) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (assocInvNat (𝟙 S) (𝟙 R') (braid R S')) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ assocInv S R' (R ⊗ S')) (whiskerRightIso (tensorIdLeft S R' (braid R S')) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ R') R S').symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFPair₂X_eq_HJN₂g (R R' S S' : B) : cyclicShiftThetaHFPair₂X R R' S S' = cyclicShiftThetaHJN₂g R R' S S' := by
  unfold cyclicShiftThetaHFPair₂X cyclicShiftThetaHJN₂g blockStrandHexToHalfLeft
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `a•`'s naturality cell `assocInvNat (𝟙 S) (𝟙 R') (braid R S')` read as the vertical mate of `a`'s. -/
def cyclicShiftThetaHJN₂ (R R' S S' : B) :
    assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (pentRev S R' S' R) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso ((vmate (assocCounit S R' (R ⊗ S')) (assocUnit S R' (S' ⊗ R)) (assocNat (𝟙 S) (𝟙 R') (braid R S')).symm).symm) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ assocInv S R' (R ⊗ S')) (whiskerRightIso (tensorIdLeft S R' (braid R S')) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ R') R S').symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

theorem thetaHJN₂g_eq_HJN₂ (R R' S S' : B) : cyclicShiftThetaHJN₂g R R' S S' = cyclicShiftThetaHJN₂ R R' S S' := by
  unfold cyclicShiftThetaHJN₂g cyclicShiftThetaHJN₂
  rw [show assocInvNat (𝟙 S) (𝟙 R') (braid R S') = (vmate (assocCounit S R' (R ⊗ S')) (assocUnit S R' (S' ⊗ R)) (assocNat (𝟙 S) (𝟙 R') (braid R S')).symm).symm from by rw [← assocInvNat_symm_eq_vmate_weak, Iso.symm_symm_eq]]

theorem thetaHFPair₂X_eq_HJN₂_d (R R' S S' : B) : cyclicShiftThetaHFPair₂X R R' S S' = cyclicShiftThetaHJN₂ R R' S S' := by
  rw [thetaHFPair₂X_eq_HJN₂g, thetaHJN₂g_eq_HJN₂]

/-- `HFPair₃X` with `HFPair₂X` replaced by `HJN₂`. -/
def cyclicShiftThetaHJD₁ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (cyclicShiftThetaHJN₂ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaH3PhiM R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHFPair₃X_eq_HJD₁ (R R' S S' : B) : cyclicShiftThetaHFPair₃X R R' S S' = cyclicShiftThetaHJD₁ R R' S S' := by
  unfold cyclicShiftThetaHFPair₃X cyclicShiftThetaHJD₁
  rw [thetaHFPair₂X_eq_HJN₂_d]

/-- `HFp` with `HFPair₃X` replaced by `HJD₁`. -/
def cyclicShiftThetaHJD₂ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₁ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHFp_eq_HJD₂ (R R' S S' : B) : cyclicShiftThetaHFp R R' S S' = cyclicShiftThetaHJD₂ R R' S S' := by
  unfold cyclicShiftThetaHFp cyclicShiftThetaHJD₂
  rw [thetaHFPair₃X_eq_HJD₁]

/-- `HGSeg₁₁` with `HFp` replaced by `HJD₂`. -/
def cyclicShiftThetaHJD₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ((cyclicShiftPBrickPFrame S S' R R').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHGSeg₁₁_eq_HJD₃ (R R' S S' : B) : cyclicShiftThetaHGSeg₁₁ R R' S S' = cyclicShiftThetaHJD₃ R R' S S' := by
  unfold cyclicShiftThetaHGSeg₁₁ cyclicShiftThetaHJD₃
  rw [thetaHFp_eq_HJD₂]

/-- `HJN₁` with `HGSeg₁₁` replaced by `HJD₃`. -/
def cyclicShiftThetaHJD₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₄ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJN₁_eq_HJD₄ (R R' S S' : B) : cyclicShiftThetaHJN₁ R R' S S' = cyclicShiftThetaHJD₄ R R' S S' := by
  unfold cyclicShiftThetaHJN₁ cyclicShiftThetaHJD₄
  rw [thetaHGSeg₁₁_eq_HJD₃]

/-- The kill `whiskerRightEquivCounit (assocUnit S' S R').symm R` written as the inverse of the whiskered unit — the cells of the step gathered. -/
def cyclicShiftThetaHJN₃g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ((whiskerRightEquivCounit (assocUnit S' S R').symm R).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJD₃_eq_HJN₃g (R R' S S' : B) : cyclicShiftThetaHJD₃ R R' S S' = cyclicShiftThetaHJN₃g R R' S S' := by
  unfold cyclicShiftThetaHJD₃ cyclicShiftThetaHJN₃g cyclicShiftPBrickPFrame
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The kill `whiskerRightEquivCounit (assocUnit S' S R').symm R` written as the inverse of the whiskered unit. -/
def cyclicShiftThetaHJN₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJN₃g_eq_HJN₃ (R R' S S' : B) : cyclicShiftThetaHJN₃g R R' S S' = cyclicShiftThetaHJN₃ R R' S S' := by
  unfold cyclicShiftThetaHJN₃g cyclicShiftThetaHJN₃
  rw [show (whiskerRightEquivCounit (assocUnit S' S R').symm R).symm = whiskerRightEquivUnit (assocUnit S' S R') R from by rw [whiskerRightEquivCounit_symm_eq (assocUnit S' S R') R, Iso.symm_symm_eq]]

theorem thetaHJD₃_eq_HJN₃_d (R R' S S' : B) : cyclicShiftThetaHJD₃ R R' S S' = cyclicShiftThetaHJN₃ R R' S S' := by
  rw [thetaHJD₃_eq_HJN₃g, thetaHJN₃g_eq_HJN₃]

/-- `HJD₄` with `HJD₃` replaced by `HJN₃`. -/
def cyclicShiftThetaHJD₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJN₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₄ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₄_eq_HJD₅ (R R' S S' : B) : cyclicShiftThetaHJD₄ R R' S S' = cyclicShiftThetaHJD₅ R R' S S' := by
  unfold cyclicShiftThetaHJD₄ cyclicShiftThetaHJD₅
  rw [thetaHJD₃_eq_HJN₃_d]

/-- The kill `whiskerRightEquivCounit (assocUnit S R' R).symm S'` written as the inverse of the whiskered unit — the cells of the step gathered. -/
def cyclicShiftThetaHJN₄g (R R' S S' : B) :
    blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit S (R' ⊗ R) S').symm) (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' R) S').symm) (assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit S (R' ⊗ R) S').symm) ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (assocUnit S R' R).symm S') (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit (S ⊗ R') R S').symm) (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (whiskerRightIso (tensorIdLeft S R' (braid R S')).symm (assoc S R' (S' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 R') (braid R S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator S R' R S').symm) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (assocCounit S (R' ⊗ R) S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaH3PhiM_eq_HJN₄g (R R' S S' : B) : cyclicShiftThetaH3PhiM R R' S S' = cyclicShiftThetaHJN₄g R R' S S' := by
  unfold cyclicShiftThetaH3PhiM cyclicShiftThetaHJN₄g demateLeft cyclicShiftThetaH3ThetaM blockBraidHalfLBackTail
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The kill `whiskerRightEquivCounit (assocUnit S R' R).symm S'` written as the inverse of the whiskered unit. -/
def cyclicShiftThetaHJN₄ (R R' S S' : B) :
    blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit S (R' ⊗ R) S').symm) (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' R) S').symm) (assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit S (R' ⊗ R) S').symm) ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S R' R) S').symm) (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit (S ⊗ R') R S').symm) (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (whiskerRightIso (tensorIdLeft S R' (braid R S')).symm (assoc S R' (S' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 R') (braid R S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator S R' R S').symm) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (assocCounit S (R' ⊗ R) S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHJN₄g_eq_HJN₄ (R R' S S' : B) : cyclicShiftThetaHJN₄g R R' S S' = cyclicShiftThetaHJN₄ R R' S S' := by
  unfold cyclicShiftThetaHJN₄g cyclicShiftThetaHJN₄
  rw [whiskerRightEquivCounit_symm_eq (assocUnit S R' R) S']

theorem thetaH3PhiM_eq_HJN₄_d (R R' S S' : B) : cyclicShiftThetaH3PhiM R R' S S' = cyclicShiftThetaHJN₄ R R' S S' := by
  rw [thetaH3PhiM_eq_HJN₄g, thetaHJN₄g_eq_HJN₄]

/-- `HJD₁` with `H3PhiM` replaced by `HJN₄`. -/
def cyclicShiftThetaHJD₆ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (cyclicShiftThetaHJN₂ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJN₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJD₁_eq_HJD₆ (R R' S S' : B) : cyclicShiftThetaHJD₁ R R' S S' = cyclicShiftThetaHJD₆ R R' S S' := by
  unfold cyclicShiftThetaHJD₁ cyclicShiftThetaHJD₆
  rw [thetaH3PhiM_eq_HJN₄_d]

/-- `HJD₂` with `HJD₁` replaced by `HJD₆`. -/
def cyclicShiftThetaHJD₇ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₆ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHJD₂_eq_HJD₇ (R R' S S' : B) : cyclicShiftThetaHJD₂ R R' S S' = cyclicShiftThetaHJD₇ R R' S S' := by
  unfold cyclicShiftThetaHJD₂ cyclicShiftThetaHJD₇
  rw [thetaHJD₁_eq_HJD₆]

/-- `HJN₃` with `HJD₂` replaced by `HJD₇`. -/
def cyclicShiftThetaHJD₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₇ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJN₃_eq_HJD₈ (R R' S S' : B) : cyclicShiftThetaHJN₃ R R' S S' = cyclicShiftThetaHJD₈ R R' S S' := by
  unfold cyclicShiftThetaHJN₃ cyclicShiftThetaHJD₈
  rw [thetaHJD₂_eq_HJD₇]

/-- `HJD₅` with `HJN₃` replaced by `HJD₈`. -/
def cyclicShiftThetaHJD₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₄ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₅_eq_HJD₉ (R R' S S' : B) : cyclicShiftThetaHJD₅ R R' S S' = cyclicShiftThetaHJD₉ R R' S S' := by
  unfold cyclicShiftThetaHJD₅ cyclicShiftThetaHJD₉
  rw [thetaHJN₃_eq_HJD₈]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₁ (R R' S S' : B) :
    braid R (S ⊗ (S' ⊗ R')) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((braidNat (𝟙 R) (assocInv S S' R')).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso ((slideWhiskerRightFreeBreenI R S S' R').symm) ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ((braidNat (𝟙 R) (assoc S' S R')).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) ((𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit S' S R') ≪⊗≫
    Iso.refl _

/-- `HGSeg₄` cut into segments. -/
def cyclicShiftThetaHJL₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaHGSeg₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHJSeg₁ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocUnit S S' R').symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHGSeg₄_eq_HJL₁ (R R' S S' : B) : cyclicShiftThetaHGSeg₄ R R' S S' = cyclicShiftThetaHJL₁ R R' S S' := by
  unfold cyclicShiftThetaHGSeg₄ cyclicShiftThetaHJL₁ cyclicShiftThetaHJSeg₁ cyclicShiftThetaHJSeg₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHGSeg₄_eq_HJL₁_cut (R R' S S' : B) : cyclicShiftThetaHGSeg₄ R R' S S' = cyclicShiftThetaHJL₁ R R' S S' := by
  rw [thetaHGSeg₄_eq_HJL₁]

/-- The kill `whiskerLeftEquivCounit R (assocUnit S S' R').symm` written as the inverse of the whiskered unit. -/
def cyclicShiftThetaHJN₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (cyclicShiftThetaHGSeg₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHJSeg₁ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHJL₁_eq_HJN₅ (R R' S S' : B) : cyclicShiftThetaHJL₁ R R' S S' = cyclicShiftThetaHJN₅ R R' S S' := by
  unfold cyclicShiftThetaHJL₁ cyclicShiftThetaHJN₅
  rw [whiskerLeftEquivCounit_symm_eq R (assocUnit S S' R')]

theorem thetaHGSeg₄_eq_HJN₅_d (R R' S S' : B) : cyclicShiftThetaHGSeg₄ R R' S S' = cyclicShiftThetaHJN₅ R R' S S' := by
  rw [thetaHGSeg₄_eq_HJL₁_cut, thetaHJL₁_eq_HJN₅]

/-- `HJD₉` with `HGSeg₄` replaced by `HJN₅`. -/
def cyclicShiftThetaHJD₁₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₉_eq_HJD₁₀ (R R' S S' : B) : cyclicShiftThetaHJD₉ R R' S S' = cyclicShiftThetaHJD₁₀ R R' S S' := by
  unfold cyclicShiftThetaHJD₉ cyclicShiftThetaHJD₁₀
  rw [thetaHGSeg₄_eq_HJN₅_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₃ (R R' S S' : B) :
    (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅
      assocInv S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (pentRev S R' S' R) ≪⊗≫
    whiskerRightIso ((vmate (assocCounit S R' (R ⊗ S')) (assocUnit S R' (S' ⊗ R)) (assocNat (𝟙 S) (𝟙 R') (braid R S')).symm).symm) (assocInv (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₄ (R R' S S' : B) :
    assoc S R' (R ⊗ S') ≫ assocInv S R' (R ⊗ S') ≅
      assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' :=
  Iso.refl _ ≪⊗≫
    (assocUnit S R' (R ⊗ S')).symm ≪⊗≫
    (assocCounit (S ⊗ R') R S').symm ≪⊗≫
    Iso.refl _

/-- `HJN₂` cut into segments. -/
def cyclicShiftThetaHJL₂ (R R' S S' : B) :
    assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≅
      assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S')) (cyclicShiftThetaHJSeg₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ assocInv S R' (R ⊗ S')) (whiskerRightIso (tensorIdLeft S R' (braid R S')) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₄ R R' S S') ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJN₂_eq_HJL₂ (R R' S S' : B) : cyclicShiftThetaHJN₂ R R' S S' = cyclicShiftThetaHJL₂ R R' S S' := by
  unfold cyclicShiftThetaHJN₂ cyclicShiftThetaHJL₂ cyclicShiftThetaHJSeg₃ cyclicShiftThetaHJSeg₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJN₂_eq_HJL₂_cut (R R' S S' : B) : cyclicShiftThetaHJN₂ R R' S S' = cyclicShiftThetaHJL₂ R R' S S' := by
  rw [thetaHJN₂_eq_HJL₂]

/-- `HJD₆` with `HJN₂` cut into segments. -/
def cyclicShiftThetaHJL₃ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (cyclicShiftThetaHJL₂ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJN₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJD₆_eq_HJL₃ (R R' S S' : B) : cyclicShiftThetaHJD₆ R R' S S' = cyclicShiftThetaHJL₃ R R' S S' := by
  unfold cyclicShiftThetaHJD₆ cyclicShiftThetaHJL₃
  rw [thetaHJN₂_eq_HJL₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₅ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≅
      assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit S (R' ⊗ R) S').symm) (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S') ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' R) S').symm) (assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit S (R' ⊗ R) S').symm) ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S R' R) S').symm) (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) ((assocUnit (S ⊗ R') R S').symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₆ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (whiskerRightIso (tensorIdLeft S R' (braid R S')).symm (assoc S R' (S' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 R') (braid R S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator S R' R S').symm) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (assocCounit S (R' ⊗ R) S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- `HJN₄` cut into segments. -/
def cyclicShiftThetaHJL₄ (R R' S S' : B) :
    blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₅ R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHJSeg₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJN₄_eq_HJL₄ (R R' S S' : B) : cyclicShiftThetaHJN₄ R R' S S' = cyclicShiftThetaHJL₄ R R' S S' := by
  unfold cyclicShiftThetaHJN₄ cyclicShiftThetaHJL₄ cyclicShiftThetaHJSeg₅ cyclicShiftThetaHJSeg₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJN₄_eq_HJL₄_cut (R R' S S' : B) : cyclicShiftThetaHJN₄ R R' S S' = cyclicShiftThetaHJL₄ R R' S S' := by
  rw [thetaHJN₄_eq_HJL₄]

/-- `HJD₆` with `HJN₄` cut into segments. -/
def cyclicShiftThetaHJL₅ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (cyclicShiftThetaHJL₂ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHJL₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJL₃_eq_HJL₅ (R R' S S' : B) : cyclicShiftThetaHJL₃ R R' S S' = cyclicShiftThetaHJL₅ R R' S S' := by
  unfold cyclicShiftThetaHJL₃ cyclicShiftThetaHJL₅
  rw [thetaHJN₄_eq_HJL₄_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHJPair₁Y (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ assocInv S R' (R ⊗ S') ≅
      assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (cyclicShiftThetaHJSeg₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₅ R R' S S') (assoc (S ⊗ R') R S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₁ (R R' S S' : B) := whiskerLeftIso _ (tensorIdLeft S R' (braid R S')) ≪≫ whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₁x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') _ ≪≫ whiskerLeftIso _ (tensorIdLeft S R' (braid R S'))

theorem thetaHJPair₁_eq (R R' S S' : B) : cyclicShiftThetaHJPair₁ R R' S S' = cyclicShiftThetaHJPair₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The junction with r1, r2, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₁g (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁ R R' S S') (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHJSeg₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₅_eq_HJF₁g (R R' S S' : B) : cyclicShiftThetaHJL₅ R R' S S' = cyclicShiftThetaHJF₁g R R' S S' := by
  unfold cyclicShiftThetaHJL₅ cyclicShiftThetaHJF₁g cyclicShiftThetaHJL₂ cyclicShiftThetaHJL₄ cyclicShiftThetaHJPair₁ cyclicShiftThetaHJPair₁Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 1. -/
def cyclicShiftThetaHJF₁ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁x R R' S S') (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHJSeg₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₁g_eq_HJF₁ (R R' S S' : B) : cyclicShiftThetaHJF₁g R R' S S' = cyclicShiftThetaHJF₁ R R' S S' := by
  unfold cyclicShiftThetaHJF₁g cyclicShiftThetaHJF₁
  rw [thetaHJPair₁_eq]

theorem thetaHJD₆_eq_HJF₁_d (R R' S S' : B) : cyclicShiftThetaHJD₆ R R' S S' = cyclicShiftThetaHJF₁ R R' S S' := by
  rw [thetaHJD₆_eq_HJL₃, thetaHJL₃_eq_HJL₅, thetaHJL₅_eq_HJF₁g, thetaHJF₁g_eq_HJF₁]

/-- `HJD₇` with `HJD₆` replaced by `HJF₁`. -/
def cyclicShiftThetaHJD₁₁ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJF₁ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHJD₇_eq_HJD₁₁ (R R' S S' : B) : cyclicShiftThetaHJD₇ R R' S S' = cyclicShiftThetaHJD₁₁ R R' S S' := by
  unfold cyclicShiftThetaHJD₇ cyclicShiftThetaHJD₁₁
  rw [thetaHJD₆_eq_HJF₁_d]

/-- `HJD₈` with `HJD₇` replaced by `HJD₁₁`. -/
def cyclicShiftThetaHJD₁₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₁₁ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJD₈_eq_HJD₁₂ (R R' S S' : B) : cyclicShiftThetaHJD₈ R R' S S' = cyclicShiftThetaHJD₁₂ R R' S S' := by
  unfold cyclicShiftThetaHJD₈ cyclicShiftThetaHJD₁₂
  rw [thetaHJD₇_eq_HJD₁₁]

/-- `HJD₁₀` with `HJD₈` replaced by `HJD₁₂`. -/
def cyclicShiftThetaHJD₁₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₁₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₀_eq_HJD₁₃ (R R' S S' : B) : cyclicShiftThetaHJD₁₀ R R' S S' = cyclicShiftThetaHJD₁₃ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₀ cyclicShiftThetaHJD₁₃
  rw [thetaHJD₈_eq_HJD₁₂]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₇ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (tensorIdLeft S R' (braid R S')).symm (assoc S R' (S' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 R') (braid R S')) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator S R' R S').symm) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ≪⊗≫
    whiskerRightIso (assocCounit S (R' ⊗ R) S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ≪⊗≫
    Iso.refl _

/-- `HJSeg₆` cut into segments. -/
def cyclicShiftThetaHJL₆ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₇ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₆_eq_HJL₆ (R R' S S' : B) : cyclicShiftThetaHJSeg₆ R R' S S' = cyclicShiftThetaHJL₆ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₆ cyclicShiftThetaHJL₆ cyclicShiftThetaHJSeg₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₆_eq_HJL₆_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₆ R R' S S' = cyclicShiftThetaHJL₆ R R' S S' := by
  rw [thetaHJSeg₆_eq_HJL₆]

/-- `HJF₁` with `HJSeg₆` cut into segments. -/
def cyclicShiftThetaHJL₇ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁x R R' S S') (assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHJL₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHJF₁_eq_HJL₇ (R R' S S' : B) : cyclicShiftThetaHJF₁ R R' S S' = cyclicShiftThetaHJL₇ R R' S S' := by
  unfold cyclicShiftThetaHJF₁ cyclicShiftThetaHJL₇
  rw [thetaHJSeg₆_eq_HJL₆_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHJPair₂ (R R' S S' : B) := whiskerRightIso (tensorIdLeft S R' (braid R S')) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaH3PentFrame R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHJPair₂x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaH3PentFrame R R' S S') ≪≫ whiskerRightIso (tensorIdLeft S R' (braid R S')) _

theorem thetaHJPair₂_eq (R R' S S' : B) : cyclicShiftThetaHJPair₂ R R' S S' = cyclicShiftThetaHJPair₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The junction with r1, r2, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₂g (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (cyclicShiftThetaHJPair₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₇ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₇_eq_HJF₂g (R R' S S' : B) : cyclicShiftThetaHJL₇ R R' S S' = cyclicShiftThetaHJF₂g R R' S S' := by
  unfold cyclicShiftThetaHJL₇ cyclicShiftThetaHJF₂g cyclicShiftThetaHJPair₁x cyclicShiftThetaHJL₆ cyclicShiftThetaHJPair₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 1. -/
def cyclicShiftThetaHJF₂ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (cyclicShiftThetaHJPair₂x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₇ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₂g_eq_HJF₂ (R R' S S' : B) : cyclicShiftThetaHJF₂g R R' S S' = cyclicShiftThetaHJF₂ R R' S S' := by
  unfold cyclicShiftThetaHJF₂g cyclicShiftThetaHJF₂
  rw [thetaHJPair₂_eq]

theorem thetaHJF₁_eq_HJF₂_d (R R' S S' : B) : cyclicShiftThetaHJF₁ R R' S S' = cyclicShiftThetaHJF₂ R R' S S' := by
  rw [thetaHJF₁_eq_HJL₇, thetaHJL₇_eq_HJF₂g, thetaHJF₂g_eq_HJF₂]

/-- `HJD₁₁` with `HJF₁` replaced by `HJF₂`. -/
def cyclicShiftThetaHJD₁₄ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJF₂ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₁_eq_HJD₁₄ (R R' S S' : B) : cyclicShiftThetaHJD₁₁ R R' S S' = cyclicShiftThetaHJD₁₄ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₁ cyclicShiftThetaHJD₁₄
  rw [thetaHJF₁_eq_HJF₂_d]

/-- `HJD₁₂` with `HJD₁₁` replaced by `HJD₁₄`. -/
def cyclicShiftThetaHJD₁₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₁₄ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₂_eq_HJD₁₅ (R R' S S' : B) : cyclicShiftThetaHJD₁₂ R R' S S' = cyclicShiftThetaHJD₁₅ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₂ cyclicShiftThetaHJD₁₅
  rw [thetaHJD₁₁_eq_HJD₁₄]

/-- `HJD₁₃` with `HJD₁₂` replaced by `HJD₁₅`. -/
def cyclicShiftThetaHJD₁₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₁₅ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₃_eq_HJD₁₆ (R R' S S' : B) : cyclicShiftThetaHJD₁₃ R R' S S' = cyclicShiftThetaHJD₁₆ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₃ cyclicShiftThetaHJD₁₆
  rw [thetaHJD₁₂_eq_HJD₁₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHJSeg₈ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ ((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (assocNat (𝟙 S) (𝟙 R') (braid R S')) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator S R' R S').symm) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ≪⊗≫
    whiskerRightIso (assocCounit S (R' ⊗ R) S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) ≪⊗≫
    Iso.refl _

/-- `HJSeg₇` cut into segments. -/
def cyclicShiftThetaHJL₈ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assoc S R' (S' ⊗ R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso ((tensorIdLeft S R' (braid R S')).symm) (assoc S R' (S' ⊗ R))) ≪⊗≫
    cyclicShiftThetaHJSeg₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJSeg₇_eq_HJL₈ (R R' S S' : B) : cyclicShiftThetaHJSeg₇ R R' S S' = cyclicShiftThetaHJL₈ R R' S S' := by
  unfold cyclicShiftThetaHJSeg₇ cyclicShiftThetaHJL₈ cyclicShiftThetaHJSeg₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJSeg₇_eq_HJL₈_cut (R R' S S' : B) : cyclicShiftThetaHJSeg₇ R R' S S' = cyclicShiftThetaHJL₈ R R' S S' := by
  rw [thetaHJSeg₇_eq_HJL₈]

/-- `HJF₂` with `HJSeg₇` cut into segments. -/
def cyclicShiftThetaHJL₉ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (cyclicShiftThetaHJPair₂x R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJL₈ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₂_eq_HJL₉ (R R' S S' : B) : cyclicShiftThetaHJF₂ R R' S S' = cyclicShiftThetaHJL₉ R R' S S' := by
  unfold cyclicShiftThetaHJF₂ cyclicShiftThetaHJL₉
  rw [thetaHJSeg₇_eq_HJL₈_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₁ (R R' S S' : B) := (tensorIdLeft S R' (braid R S')) ≪≫ ((tensorIdLeft S R' (braid R S')).symm)

theorem thetaHJPairC₁_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₁ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The junction with r1, r2, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₃g (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ ((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (cyclicShiftThetaHJPairC₁ R R' S S') (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJL₉_eq_HJF₃g (R R' S S' : B) : cyclicShiftThetaHJL₉ R R' S S' = cyclicShiftThetaHJF₃g R R' S S' := by
  unfold cyclicShiftThetaHJL₉ cyclicShiftThetaHJF₃g cyclicShiftThetaHJPair₂x cyclicShiftThetaHJL₈ cyclicShiftThetaHJPairC₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 1. -/
def cyclicShiftThetaHJF₃ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (cyclicShiftThetaHJSeg₃ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₁Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ ((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 R') ⊗ₘ braid R S'))) (assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₈ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₃g_eq_HJF₃ (R R' S S' : B) : cyclicShiftThetaHJF₃g R R' S S' = cyclicShiftThetaHJF₃ R R' S S' := by
  unfold cyclicShiftThetaHJF₃g cyclicShiftThetaHJF₃
  rw [thetaHJPairC₁_eq]

theorem thetaHJF₂_eq_HJF₃_d (R R' S S' : B) : cyclicShiftThetaHJF₂ R R' S S' = cyclicShiftThetaHJF₃ R R' S S' := by
  rw [thetaHJF₂_eq_HJL₉, thetaHJL₉_eq_HJF₃g, thetaHJF₃g_eq_HJF₃]

/-- `HJD₁₄` with `HJF₂` replaced by `HJF₃`. -/
def cyclicShiftThetaHJD₁₇ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJF₃ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₄_eq_HJD₁₇ (R R' S S' : B) : cyclicShiftThetaHJD₁₄ R R' S S' = cyclicShiftThetaHJD₁₇ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₄ cyclicShiftThetaHJD₁₇
  rw [thetaHJF₂_eq_HJF₃_d]

/-- `HJD₁₅` with `HJD₁₄` replaced by `HJD₁₇`. -/
def cyclicShiftThetaHJD₁₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₁₇ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₅_eq_HJD₁₈ (R R' S S' : B) : cyclicShiftThetaHJD₁₅ R R' S S' = cyclicShiftThetaHJD₁₈ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₅ cyclicShiftThetaHJD₁₈
  rw [thetaHJD₁₄_eq_HJD₁₇]

/-- `HJD₁₆` with `HJD₁₅` replaced by `HJD₁₈`. -/
def cyclicShiftThetaHJD₁₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₁₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₆_eq_HJD₁₉ (R R' S S' : B) : cyclicShiftThetaHJD₁₆ R R' S S' = cyclicShiftThetaHJD₁₉ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₆ cyclicShiftThetaHJD₁₉
  rw [thetaHJD₁₅_eq_HJD₁₈]

/-- The junction with r1, r2, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₄g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (cyclicShiftThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerRightIso (λ_ ((𝟙 S ⊗ₘ assocInv R' S' R)) ≪≫ (ρ_ ((𝟙 S ⊗ₘ assocInv R' S' R))).symm ≪≫ whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerLeftEquivUnit S (assocUnit R' S' R)) ≪≫ (α_ ((𝟙 S ⊗ₘ assocInv R' S' R)) ((𝟙 S ⊗ₘ assoc R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R))).symm) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHEPhiR_eq_HJF₄g (R R' S S' : B) : cyclicShiftThetaHEPhiR R R' S S' = cyclicShiftThetaHJF₄g R R' S S' := by
  unfold cyclicShiftThetaHEPhiR cyclicShiftThetaHJF₄g demateLeft cyclicShiftThetaHEThetaR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 2. -/
def cyclicShiftThetaHJF₄ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (cyclicShiftThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((𝟙 S ⊗ₘ assocInv R' S' R))) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₄g_eq_HJF₄ (R R' S S' : B) : cyclicShiftThetaHJF₄g R R' S S' = cyclicShiftThetaHJF₄ R R' S S' := by
  unfold cyclicShiftThetaHJF₄g cyclicShiftThetaHJF₄
  rw [show λ_ ((𝟙 S ⊗ₘ assocInv R' S' R)) ≪≫ (ρ_ ((𝟙 S ⊗ₘ assocInv R' S' R))).symm ≪≫ whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (whiskerLeftEquivUnit S (assocUnit R' S' R)) ≪≫ (α_ ((𝟙 S ⊗ₘ assocInv R' S' R)) ((𝟙 S ⊗ₘ assoc R' S' R)) ((𝟙 S ⊗ₘ assocInv R' S' R))).symm = whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((𝟙 S ⊗ₘ assocInv R' S' R)) from (whiskerRightIso_unit_eq_of_triangle ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((whiskerLeftEquivUnit S (assocUnit R' S' R)).symm) (whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left S R' S' R)).symm]

theorem thetaHEPhiR_eq_HJF₄_d (R R' S S' : B) : cyclicShiftThetaHEPhiR R R' S S' = cyclicShiftThetaHJF₄ R R' S S' := by
  rw [thetaHEPhiR_eq_HJF₄g, thetaHJF₄g_eq_HJF₄]

/-- `HJD₁₇` with `HEPhiR` replaced by `HJF₄`. -/
def cyclicShiftThetaHJD₂₀ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJF₃ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJF₄ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₇_eq_HJD₂₀ (R R' S S' : B) : cyclicShiftThetaHJD₁₇ R R' S S' = cyclicShiftThetaHJD₂₀ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₇ cyclicShiftThetaHJD₂₀
  rw [thetaHEPhiR_eq_HJF₄_d]

/-- `HJD₁₈` with `HJD₁₇` replaced by `HJD₂₀`. -/
def cyclicShiftThetaHJD₂₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₂₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₈_eq_HJD₂₁ (R R' S S' : B) : cyclicShiftThetaHJD₁₈ R R' S S' = cyclicShiftThetaHJD₂₁ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₈ cyclicShiftThetaHJD₂₁
  rw [thetaHJD₁₇_eq_HJD₂₀]

/-- `HJD₁₉` with `HJD₁₈` replaced by `HJD₂₁`. -/
def cyclicShiftThetaHJD₂₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₂₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₁₉_eq_HJD₂₂ (R R' S S' : B) : cyclicShiftThetaHJD₁₉ R R' S S' = cyclicShiftThetaHJD₂₂ R R' S S' := by
  unfold cyclicShiftThetaHJD₁₉ cyclicShiftThetaHJD₂₂
  rw [thetaHJD₁₈_eq_HJD₂₁]

/-- An inverse pair. -/
def cyclicShiftThetaHJPairC₂ (R R' S S' : B) := ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ≪≫ (whiskerLeftEquivCounit S (assocCounit R' S' R))

theorem thetaHJPairC₂_eq (R R' S S' : B) : cyclicShiftThetaHJPairC₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The junction with r1, r2, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₅g (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (cyclicShiftThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPairC₂ R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJF₄_eq_HJF₅g (R R' S S' : B) : cyclicShiftThetaHJF₄ R R' S S' = cyclicShiftThetaHJF₅g R R' S S' := by
  unfold cyclicShiftThetaHJF₄ cyclicShiftThetaHJF₅g cyclicShiftThetaHJPairC₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The junction with r1, r2, reduction step 2. -/
def cyclicShiftThetaHJF₅ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' S' R)).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R)) (cyclicShiftThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHJF₅g_eq_HJF₅ (R R' S S' : B) : cyclicShiftThetaHJF₅g R R' S S' = cyclicShiftThetaHJF₅ R R' S S' := by
  unfold cyclicShiftThetaHJF₅g cyclicShiftThetaHJF₅
  rw [thetaHJPairC₂_eq]

theorem thetaHJF₄_eq_HJF₅_d (R R' S S' : B) : cyclicShiftThetaHJF₄ R R' S S' = cyclicShiftThetaHJF₅ R R' S S' := by
  rw [thetaHJF₄_eq_HJF₅g, thetaHJF₅g_eq_HJF₅]

/-- `HJD₂₀` with `HJF₄` replaced by `HJF₅`. -/
def cyclicShiftThetaHJD₂₃ (R R' S S' : B) :
    assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJF₃ R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHJF₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHJD₂₀_eq_HJD₂₃ (R R' S S' : B) : cyclicShiftThetaHJD₂₀ R R' S S' = cyclicShiftThetaHJD₂₃ R R' S S' := by
  unfold cyclicShiftThetaHJD₂₀ cyclicShiftThetaHJD₂₃
  rw [thetaHJF₄_eq_HJF₅_d]

/-- `HJD₂₁` with `HJD₂₀` replaced by `HJD₂₃`. -/
def cyclicShiftThetaHJD₂₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R' S') R).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHGSeg₁₀ R R' S S') (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHJD₂₃ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHJD₂₁_eq_HJD₂₄ (R R' S S' : B) : cyclicShiftThetaHJD₂₁ R R' S S' = cyclicShiftThetaHJD₂₄ R R' S S' := by
  unfold cyclicShiftThetaHJD₂₁ cyclicShiftThetaHJD₂₄
  rw [thetaHJD₂₀_eq_HJD₂₃]

/-- `HJD₂₂` with `HJD₂₁` replaced by `HJD₂₄`. -/
def cyclicShiftThetaHJD₂₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    (cyclicShiftReduce₀Step1 R R' S S').symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₂₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHJD₂₂_eq_HJD₂₅ (R R' S S' : B) : cyclicShiftThetaHJD₂₂ R R' S S' = cyclicShiftThetaHJD₂₅ R R' S S' := by
  unfold cyclicShiftThetaHJD₂₂ cyclicShiftThetaHJD₂₅
  rw [thetaHJD₂₁_eq_HJD₂₄]

/-- The junction with r1, r2, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHJF₆g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      cyclicShiftMid S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) (whiskerRightIso ((whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis S' R')) R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (vmate (assocCounit S (S' ⊗ R') R) (assocUnit S (R' ⊗ S') R) (assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R')) (whiskerRightIso ((tensorLeftIso₆₆ S (breenFramedIsoMirror R S' R').symm).symm) (assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit S (R' ⊗ R) S').symm) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ assoc S (R' ⊗ R) S') (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' R S')) ((𝟙 S ⊗ₘ assoc R' R S'))) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S') (whiskerRightIso (varSrcFirst (whiskerRightEquivCounit (assocCounit S R' R) S') (pentagonator S R' R S')) ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R' R S')) ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJD₂₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHGSeg₁₂ R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJN₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
