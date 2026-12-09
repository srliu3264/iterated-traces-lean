import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26h

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 9 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 19: exchange blocks [34,55) and [55,58) (R) to enable a cancellation
* reduction step 20: slide assocUnit S' (S ⊗ R') R after, then cancel; cancel (assocCounit S' (S ⊗ R') R).symm with step 58 (right, 1 runs)
* reduction step 21: slide whiskerLeftEquivUnit S' (assocUnit S R' R) after, then cancel; cancel (whiskerLeftEquivCounit S' (assocCounit S R' R)).symm with step 57 (right, 1 runs)
* reduction step 22: slide whiskerRightEquivCounit (assocCounit S' S R') R before, then cancel; cancel (pentagonator S' S R' R).symm with step 37 (right, 1 runs)

Continued in Region6fT26j.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₆₁_eq_HKL₁₆₂ (R R' S S' : B) : cyclicShiftThetaHKL₁₆₁ R R' S S' = cyclicShiftThetaHKL₁₆₂ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₆₁ cyclicShiftThetaHKL₁₆₂ cyclicShiftThetaHKL₁₆₀ cyclicShiftThetaHKSeg₉₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₅₉_eq_HKL₁₆₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₅₉ R R' S S' = cyclicShiftThetaHKL₁₆₂ R R' S S' := by
  rw [thetaHKSeg₅₉_eq_HKL₁₆₁, thetaHKL₁₆₁_eq_HKL₁₆₂]

/-- `HKD₅₉` with `HKSeg₅₉` cut into segments. -/
def cyclicShiftThetaHKL₁₆₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₆₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₅₉_eq_HKL₁₆₃ (R R' S S' : B) : cyclicShiftThetaHKD₅₉ R R' S S' = cyclicShiftThetaHKL₁₆₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₅₉ cyclicShiftThetaHKL₁₆₃
  rw [thetaHKSeg₅₉_eq_HKL₁₆₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₂ (R R' S S' : B) :
    (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit S' S R') R) (assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- `HKPair₈Y` cut into segments. -/
def cyclicShiftThetaHKL₁₆₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) (cyclicShiftThetaHKSeg₉₂ R R' S S') ≪⊗≫
    whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPair₈Y_eq_HKL₁₆₄ (R R' S S' : B) : cyclicShiftThetaHKPair₈Y R R' S S' = cyclicShiftThetaHKL₁₆₄ R R' S S' := by
  unfold cyclicShiftThetaHKPair₈Y cyclicShiftThetaHKL₁₆₄ compCounit₂ cyclicShiftThetaHKSeg₉₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₈Y_eq_HKL₁₆₄_cut (R R' S S' : B) : cyclicShiftThetaHKPair₈Y R R' S S' = cyclicShiftThetaHKL₁₆₄ R R' S S' := by
  rw [thetaHKPair₈Y_eq_HKL₁₆₄]

/-- `HKF₁₈` with `HKPair₈Y` cut into segments. -/
def cyclicShiftThetaHKL₁₆₅ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (cyclicShiftThetaHKL₁₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₈_eq_HKL₁₆₅ (R R' S S' : B) : cyclicShiftThetaHKF₁₈ R R' S S' = cyclicShiftThetaHKL₁₆₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₈ cyclicShiftThetaHKL₁₆₅
  rw [thetaHKPair₈Y_eq_HKL₁₆₄_cut]

/-- `HKF₁₈` cut into segments. -/
def cyclicShiftThetaHKL₁₆₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) (cyclicShiftThetaHKSeg₉₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₆₅_eq_HKL₁₆₆ (R R' S S' : B) : cyclicShiftThetaHKL₁₆₅ R R' S S' = cyclicShiftThetaHKL₁₆₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₆₅ cyclicShiftThetaHKL₁₆₆ cyclicShiftThetaHKL₁₆₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₁₈_eq_HKL₁₆₆_cut (R R' S S' : B) : cyclicShiftThetaHKF₁₈ R R' S S' = cyclicShiftThetaHKL₁₆₆ R R' S S' := by
  rw [thetaHKF₁₈_eq_HKL₁₆₅, thetaHKL₁₆₅_eq_HKL₁₆₆]

/-- `HKD₅₉` with `HKF₁₈` cut into segments. -/
def cyclicShiftThetaHKL₁₆₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₆₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKL₁₆₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₆₃_eq_HKL₁₆₇ (R R' S S' : B) : cyclicShiftThetaHKL₁₆₃ R R' S S' = cyclicShiftThetaHKL₁₆₇ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₆₃ cyclicShiftThetaHKL₁₆₇
  rw [thetaHKF₁₈_eq_HKL₁₆₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₂₁X (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₉₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₁ (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₂₁X R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKSeg₉₂ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKSeg₉₂ R R' S S') ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₂₁X R R' S S') _

theorem thetaHKPair₂₁_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₁ R R' S S' = cyclicShiftThetaHKPair₂₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 19 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₀g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHKPair₂₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₆₇_eq_HKF₄₀g (R R' S S' : B) : cyclicShiftThetaHKL₁₆₇ R R' S S' = cyclicShiftThetaHKF₄₀g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₆₇ cyclicShiftThetaHKF₄₀g cyclicShiftThetaHKL₁₆₂ cyclicShiftThetaHKSeg₉₁ cyclicShiftThetaHKSeg₉₀ cyclicShiftThetaHKSeg₈₉ cyclicShiftThetaHKL₁₆₆ cyclicShiftThetaHKPair₂₁ cyclicShiftThetaHKPair₂₁X cyclicShiftThetaHKSeg₉₁ cyclicShiftThetaHKSeg₉₀ cyclicShiftThetaHKSeg₈₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 19. -/
def cyclicShiftThetaHKF₄₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHKPair₂₁x R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₀g_eq_HKF₄₀ (R R' S S' : B) : cyclicShiftThetaHKF₄₀g R R' S S' = cyclicShiftThetaHKF₄₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₀g cyclicShiftThetaHKF₄₀
  rw [thetaHKPair₂₁_eq]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₁g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKSeg₉₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (whiskerRightIso (assocUnit S' (S ⊗ R') R) (assoc S' (S ⊗ R') R)) ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₄₀_eq_HKF₄₁g (R R' S S' : B) : cyclicShiftThetaHKF₄₀ R R' S S' = cyclicShiftThetaHKF₄₁g R R' S S' := by
  unfold cyclicShiftThetaHKF₄₀ cyclicShiftThetaHKF₄₁g cyclicShiftThetaHKPair₂₁x cyclicShiftThetaHKPair₂₁X cyclicShiftThetaHKSeg₉₁ cyclicShiftThetaHKSeg₉₀ cyclicShiftThetaHKSeg₈₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 20. -/
def cyclicShiftThetaHKF₄₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKSeg₉₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc S' (S ⊗ R') R) ≪≫ (ρ_ (assoc S' (S ⊗ R') R)).symm ≪≫ whiskerLeftIso (assoc S' (S ⊗ R') R) ((assocCounit S' (S ⊗ R') R).symm) ≪≫ (α_ (assoc S' (S ⊗ R') R) (assocInv S' (S ⊗ R') R) (assoc S' (S ⊗ R') R)).symm) ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₁g_eq_HKF₄₁ (R R' S S' : B) : cyclicShiftThetaHKF₄₁g R R' S S' = cyclicShiftThetaHKF₄₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₁g cyclicShiftThetaHKF₄₁
  rw [show whiskerRightIso (assocUnit S' (S ⊗ R') R) (assoc S' (S ⊗ R') R) = λ_ (assoc S' (S ⊗ R') R) ≪≫ (ρ_ (assoc S' (S ⊗ R') R)).symm ≪≫ whiskerLeftIso (assoc S' (S ⊗ R') R) ((assocCounit S' (S ⊗ R') R).symm) ≪≫ (α_ (assoc S' (S ⊗ R') R) (assocInv S' (S ⊗ R') R) (assoc S' (S ⊗ R') R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit S' (S ⊗ R') R) (assocCounit S' (S ⊗ R') R) (assocUnit_assocCounit_left S' (S ⊗ R') R)]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKSeg₉₂ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (λ_ (assoc S' (S ⊗ R') R) ≪≫ (ρ_ (assoc S' (S ⊗ R') R)).symm ≪≫ whiskerLeftIso (assoc S' (S ⊗ R') R) ((assocCounit S' (S ⊗ R') R).symm) ≪≫ (α_ (assoc S' (S ⊗ R') R) (assocInv S' (S ⊗ R') R) (assoc S' (S ⊗ R') R)).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HKF₄₁` cut into segments. -/
def cyclicShiftThetaHKL₁₆₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₄ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₄₁_eq_HKL₁₆₈ (R R' S S' : B) : cyclicShiftThetaHKF₄₁ R R' S S' = cyclicShiftThetaHKL₁₆₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₁ cyclicShiftThetaHKL₁₆₈ cyclicShiftThetaHKSeg₉₃ cyclicShiftThetaHKSeg₉₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₄₁_eq_HKL₁₆₈_cut (R R' S S' : B) : cyclicShiftThetaHKF₄₁ R R' S S' = cyclicShiftThetaHKL₁₆₈ R R' S S' := by
  rw [thetaHKF₄₁_eq_HKL₁₆₈]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₂₂Y (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerLeftEquivUnit S' (assocUnit S R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₂ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit S' (S ⊗ R') R).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₂₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₂₂Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit S' (S ⊗ R') R).symm)

theorem thetaHKPair₂₂_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₂ R R' S S' = cyclicShiftThetaHKPair₂₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₂g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₂₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₉₄_eq_HKF₄₂g (R R' S S' : B) : cyclicShiftThetaHKSeg₉₄ R R' S S' = cyclicShiftThetaHKF₄₂g R R' S S' := by
  unfold cyclicShiftThetaHKSeg₉₄ cyclicShiftThetaHKF₄₂g cyclicShiftThetaHKPair₂₂ cyclicShiftThetaHKPair₂₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 20. -/
def cyclicShiftThetaHKF₄₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₂₂x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₂g_eq_HKF₄₂ (R R' S S' : B) : cyclicShiftThetaHKF₄₂g R R' S S' = cyclicShiftThetaHKF₄₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₂g cyclicShiftThetaHKF₄₂
  rw [thetaHKPair₂₂_eq]

theorem thetaHKSeg₉₄_eq_HKF₄₂_d (R R' S S' : B) : cyclicShiftThetaHKSeg₉₄ R R' S S' = cyclicShiftThetaHKF₄₂ R R' S S' := by
  rw [thetaHKSeg₉₄_eq_HKF₄₂g, thetaHKF₄₂g_eq_HKF₄₂]

/-- `HKL₁₆₈` with `HKSeg₉₄` replaced by `HKF₄₂`. -/
def cyclicShiftThetaHKD₆₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₄₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₆₈_eq_HKD₆₀ (R R' S S' : B) : cyclicShiftThetaHKL₁₆₈ R R' S S' = cyclicShiftThetaHKD₆₀ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₆₈ cyclicShiftThetaHKD₆₀
  rw [thetaHKSeg₉₄_eq_HKF₄₂_d]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₁₆ (R R' S S' : B) := ((assocCounit S' (S ⊗ R') R).symm) ≪≫ (assocCounit S' (S ⊗ R') R)

theorem thetaHKPairC₁₆_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₁₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₃g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₂Y R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (cyclicShiftThetaHKPairC₁₆ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKD₆₀_eq_HKF₄₃g (R R' S S' : B) : cyclicShiftThetaHKD₆₀ R R' S S' = cyclicShiftThetaHKF₄₃g R R' S S' := by
  unfold cyclicShiftThetaHKD₆₀ cyclicShiftThetaHKF₄₃g cyclicShiftThetaHKF₄₂ cyclicShiftThetaHKPair₂₂x compCounit₂ cyclicShiftThetaHKPairC₁₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 20. -/
def cyclicShiftThetaHKF₄₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₂Y R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₃g_eq_HKF₄₃ (R R' S S' : B) : cyclicShiftThetaHKF₄₃g R R' S S' = cyclicShiftThetaHKF₄₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₃g cyclicShiftThetaHKF₄₃
  rw [thetaHKPairC₁₆_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (slideAssocHexR R S' S R') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

/-- `HKPair₂₂Y` cut into segments. -/
def cyclicShiftThetaHKL₁₆₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerLeftEquivUnit S' (assocUnit S R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') ((𝟙 S' ⊗ₘ assocInv S R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPair₂₂Y_eq_HKL₁₆₉ (R R' S S' : B) : cyclicShiftThetaHKPair₂₂Y R R' S S' = cyclicShiftThetaHKL₁₆₉ R R' S S' := by
  unfold cyclicShiftThetaHKPair₂₂Y cyclicShiftThetaHKL₁₆₉ cyclicShiftThetaHKSeg₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₂₂Y_eq_HKL₁₆₉_cut (R R' S S' : B) : cyclicShiftThetaHKPair₂₂Y R R' S S' = cyclicShiftThetaHKL₁₆₉ R R' S S' := by
  rw [thetaHKPair₂₂Y_eq_HKL₁₆₉]

/-- `HKF₄₃` with `HKPair₂₂Y` cut into segments. -/
def cyclicShiftThetaHKL₁₇₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₆₉ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₃_eq_HKL₁₇₀ (R R' S S' : B) : cyclicShiftThetaHKF₄₃ R R' S S' = cyclicShiftThetaHKL₁₇₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₃ cyclicShiftThetaHKL₁₇₀
  rw [thetaHKPair₂₂Y_eq_HKL₁₆₉_cut]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₄g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) ((𝟙 S' ⊗ₘ assoc S R' R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₇₀_eq_HKF₄₄g (R R' S S' : B) : cyclicShiftThetaHKL₁₇₀ R R' S S' = cyclicShiftThetaHKF₄₄g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₇₀ cyclicShiftThetaHKF₄₄g cyclicShiftThetaHKL₁₆₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 21. -/
def cyclicShiftThetaHKF₄₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (λ_ ((𝟙 S' ⊗ₘ assoc S R' R)) ≪≫ (ρ_ ((𝟙 S' ⊗ₘ assoc S R' R))).symm ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R)) ((whiskerLeftEquivCounit S' (assocCounit S R' R)).symm) ≪≫ (α_ ((𝟙 S' ⊗ₘ assoc S R' R)) ((𝟙 S' ⊗ₘ assocInv S R' R)) ((𝟙 S' ⊗ₘ assoc S R' R))).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₄g_eq_HKF₄₄ (R R' S S' : B) : cyclicShiftThetaHKF₄₄g R R' S S' = cyclicShiftThetaHKF₄₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₄g cyclicShiftThetaHKF₄₄
  rw [show whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) ((𝟙 S' ⊗ₘ assoc S R' R)) = λ_ ((𝟙 S' ⊗ₘ assoc S R' R)) ≪≫ (ρ_ ((𝟙 S' ⊗ₘ assoc S R' R))).symm ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R)) ((whiskerLeftEquivCounit S' (assocCounit S R' R)).symm) ≪≫ (α_ ((𝟙 S' ⊗ₘ assoc S R' R)) ((𝟙 S' ⊗ₘ assocInv S R' R)) ((𝟙 S' ⊗ₘ assoc S R' R))).symm from whiskerRightIso_unit_eq_of_triangle (whiskerLeftEquivUnit S' (assocUnit S R' R)) (whiskerLeftEquivCounit S' (assocCounit S R' R)) (whiskerLeftEquiv_assocUnit_assocCounit_left S' S R' R)]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₃ (R R' S S' : B) := whiskerLeftIso _ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerLeftEquivCounit S' (assocCounit S R' R)).symm)

theorem thetaHKPair₂₃_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₃ R R' S S' = cyclicShiftThetaHKPair₂₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₅g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₃ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₄₄_eq_HKF₄₅g (R R' S S' : B) : cyclicShiftThetaHKF₄₄ R R' S S' = cyclicShiftThetaHKF₄₅g R R' S S' := by
  unfold cyclicShiftThetaHKF₄₄ cyclicShiftThetaHKF₄₅g cyclicShiftThetaHKPair₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 21. -/
def cyclicShiftThetaHKF₄₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₃x R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₅g_eq_HKF₄₅ (R R' S S' : B) : cyclicShiftThetaHKF₄₅g R R' S S' = cyclicShiftThetaHKF₄₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₅g cyclicShiftThetaHKF₄₅
  rw [thetaHKPair₂₃_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₁₇ (R R' S S' : B) := ((whiskerLeftEquivCounit S' (assocCounit S R' R)).symm) ≪≫ (whiskerLeftEquivCounit S' (assocCounit S R' R))

theorem thetaHKPairC₁₇_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₁₇ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₆g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (cyclicShiftThetaHKPairC₁₇ R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₄₅_eq_HKF₄₆g (R R' S S' : B) : cyclicShiftThetaHKF₄₅ R R' S S' = cyclicShiftThetaHKF₄₆g R R' S S' := by
  unfold cyclicShiftThetaHKF₄₅ cyclicShiftThetaHKF₄₆g cyclicShiftThetaHKPair₂₃x cyclicShiftThetaHKPairC₁₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 21. -/
def cyclicShiftThetaHKF₄₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₆g_eq_HKF₄₆ (R R' S S' : B) : cyclicShiftThetaHKF₄₆g R R' S S' = cyclicShiftThetaHKF₄₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₆g cyclicShiftThetaHKF₄₆
  rw [thetaHKPairC₁₇_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₆ (R R' S S' : B) :
    assoc (S' ⊗ S) R' R ≅
      (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₉₂` cut into segments. -/
def cyclicShiftThetaHKL₁₇₁ (R R' S S' : B) :
    (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKSeg₉₆ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit S' S R') R) (assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₉₂_eq_HKL₁₇₁ (R R' S S' : B) : cyclicShiftThetaHKSeg₉₂ R R' S S' = cyclicShiftThetaHKL₁₇₁ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₉₂ cyclicShiftThetaHKL₁₇₁ cyclicShiftThetaHKSeg₉₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₉₂_eq_HKL₁₇₁_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₉₂ R R' S S' = cyclicShiftThetaHKL₁₇₁ R R' S S' := by
  rw [thetaHKSeg₉₂_eq_HKL₁₇₁]

/-- `HKSeg₉₃` with `HKSeg₉₂` cut into segments. -/
def cyclicShiftThetaHKL₁₇₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKL₁₇₁ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₉₃_eq_HKL₁₇₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₉₃ R R' S S' = cyclicShiftThetaHKL₁₇₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₉₃ cyclicShiftThetaHKL₁₇₂
  rw [thetaHKSeg₉₂_eq_HKL₁₇₁_cut]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₇g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKSeg₉₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (α_ ((assoc S' S R' ⊗ₘ 𝟙 R)) ((assocInv S' S R' ⊗ₘ 𝟙 R)) ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso ((assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocCounit S' S R') R) ≪≫ ρ_ ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪≫ (λ_ ((assoc S' S R' ⊗ₘ 𝟙 R))).symm) (assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₇₂_eq_HKF₄₇g (R R' S S' : B) : cyclicShiftThetaHKL₁₇₂ R R' S S' = cyclicShiftThetaHKF₄₇g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₇₂ cyclicShiftThetaHKF₄₇g cyclicShiftThetaHKL₁₇₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 22. -/
def cyclicShiftThetaHKF₄₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (cyclicShiftThetaHKSeg₉₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) ((assoc S' S R' ⊗ₘ 𝟙 R))) (assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₇g_eq_HKF₄₇ (R R' S S' : B) : cyclicShiftThetaHKF₄₇g R R' S S' = cyclicShiftThetaHKF₄₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₇g cyclicShiftThetaHKF₄₇
  rw [show α_ ((assoc S' S R' ⊗ₘ 𝟙 R)) ((assocInv S' S R' ⊗ₘ 𝟙 R)) ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso ((assoc S' S R' ⊗ₘ 𝟙 R)) (whiskerRightEquivCounit (assocCounit S' S R') R) ≪≫ ρ_ ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪≫ (λ_ ((assoc S' S R' ⊗ₘ 𝟙 R))).symm = whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) ((assoc S' S R' ⊗ₘ 𝟙 R)) from (whiskerRightIso_unit_symm_eq_of_triangle (whiskerRightEquivUnit (assocUnit S' S R') R) (whiskerRightEquivCounit (assocCounit S' S R') R) (whiskerRightEquiv_assocUnit_assocCounit_left S' S R' R)).symm]

theorem thetaHKSeg₉₃_eq_HKF₄₇_d (R R' S S' : B) : cyclicShiftThetaHKSeg₉₃ R R' S S' = cyclicShiftThetaHKF₄₇ R R' S S' := by
  rw [thetaHKSeg₉₃_eq_HKL₁₇₂, thetaHKL₁₇₂_eq_HKF₄₇g, thetaHKF₄₇g_eq_HKF₄₇]

/-- `HKF₄₆` with `HKSeg₉₃` replaced by `HKF₄₇`. -/
def cyclicShiftThetaHKD₆₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₄₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₆_eq_HKD₆₁ (R R' S S' : B) : cyclicShiftThetaHKF₄₆ R R' S S' = cyclicShiftThetaHKD₆₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₆ cyclicShiftThetaHKD₆₁
  rw [thetaHKSeg₉₃_eq_HKF₄₇_d]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₄ (R R' S S' : B) := whiskerLeftIso _ ((pentagonator S' S R' R).symm) ≪≫ whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₄x (R R' S S' : B) := whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) _ ≪≫ whiskerLeftIso _ ((pentagonator S' S R' R).symm)

theorem thetaHKPair₂₄_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₄ R R' S S' = cyclicShiftThetaHKPair₂₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₈g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₂₄ R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₄₇_eq_HKF₄₈g (R R' S S' : B) : cyclicShiftThetaHKF₄₇ R R' S S' = cyclicShiftThetaHKF₄₈g R R' S S' := by
  unfold cyclicShiftThetaHKF₄₇ cyclicShiftThetaHKF₄₈g cyclicShiftThetaHKSeg₉₆ cyclicShiftThetaHKPair₂₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 22. -/
def cyclicShiftThetaHKF₄₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₂₄x R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₈g_eq_HKF₄₈ (R R' S S' : B) : cyclicShiftThetaHKF₄₈g R R' S S' = cyclicShiftThetaHKF₄₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₈g cyclicShiftThetaHKF₄₈
  rw [thetaHKPair₂₄_eq]

theorem thetaHKF₄₇_eq_HKF₄₈_d (R R' S S' : B) : cyclicShiftThetaHKF₄₇ R R' S S' = cyclicShiftThetaHKF₄₈ R R' S S' := by
  rw [thetaHKF₄₇_eq_HKF₄₈g, thetaHKF₄₈g_eq_HKF₄₈]

/-- `HKD₆₁` with `HKF₄₇` replaced by `HKF₄₈`. -/
def cyclicShiftThetaHKD₆₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₄₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₁_eq_HKD₆₂ (R R' S S' : B) : cyclicShiftThetaHKD₆₁ R R' S S' = cyclicShiftThetaHKD₆₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₁ cyclicShiftThetaHKD₆₂
  rw [thetaHKF₄₇_eq_HKF₄₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₃₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

/-- `HKF₄₈` cut into segments. -/
def cyclicShiftThetaHKL₁₇₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₉₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
