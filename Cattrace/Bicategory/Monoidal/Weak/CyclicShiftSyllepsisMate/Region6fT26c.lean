import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26b

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 3 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 3: cancel assocCounit R (S ⊗ S') R' with step 31 (right, 1 runs)
* reduction step 4: cancel whiskerRightEquivCounit (assocCounit R S S') R' with step 38 (right, 1 runs)
* reduction step 5: cancel (assocUnit S' (S ⊗ R') R).symm with step 70 (right, 1 runs)
* reduction step 6: cancel (whiskerLeftEquivUnit S' (assocUnit S R' R)).symm with step 71 (right, 1 runs)

Continued in Region6fT26d.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₈_eq_HKL₃₇ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₈ R R' S S' = cyclicShiftThetaHKL₃₇ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₈ cyclicShiftThetaHKL₃₇ cyclicShiftThetaHKSeg₂₂ cyclicShiftThetaHKSeg₂₃ cyclicShiftThetaHKSeg₂₄ cyclicShiftThetaHKSeg₂₅ cyclicShiftThetaHKSeg₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₈_eq_HKL₃₇_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₈ R R' S S' = cyclicShiftThetaHKL₃₇ R R' S S' := by
  rw [thetaHKSeg₁₈_eq_HKL₃₇]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃ (R R' S S' : B) := whiskerRightIso (assocCounit R (S ⊗ S') R') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (braid R ((S ⊗ S') ⊗ R')) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm))

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (braid R ((S ⊗ S') ⊗ R')) ((whiskerRightEquivUnit (assocUnit S S' R') R).symm)) ≪≫ whiskerRightIso (assocCounit R (S ⊗ S') R') _

theorem thetaHKPair₃_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃ R R' S S' = cyclicShiftThetaHKPair₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅g (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      braid R ((S ⊗ S') ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₂₃_eq_HKF₅g (R R' S S' : B) : cyclicShiftThetaHKSeg₂₃ R R' S S' = cyclicShiftThetaHKF₅g R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₃ cyclicShiftThetaHKF₅g cyclicShiftThetaHKPair₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 3. -/
def cyclicShiftThetaHKF₅ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      braid R ((S ⊗ S') ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₃x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₅g_eq_HKF₅ (R R' S S' : B) : cyclicShiftThetaHKF₅g R R' S S' = cyclicShiftThetaHKF₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₅g cyclicShiftThetaHKF₅
  rw [thetaHKPair₃_eq]

theorem thetaHKSeg₂₃_eq_HKF₅_d (R R' S S' : B) : cyclicShiftThetaHKSeg₂₃ R R' S S' = cyclicShiftThetaHKF₅ R R' S S' := by
  rw [thetaHKSeg₂₃_eq_HKF₅g, thetaHKF₅g_eq_HKF₅]

/-- `HKL₃₇` with `HKSeg₂₃` replaced by `HKF₅`. -/
def cyclicShiftThetaHKD₈ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₅ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₂₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₅ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₃₇_eq_HKD₈ (R R' S S' : B) : cyclicShiftThetaHKL₃₇ R R' S S' = cyclicShiftThetaHKD₈ R R' S S' := by
  unfold cyclicShiftThetaHKL₃₇ cyclicShiftThetaHKD₈
  rw [thetaHKSeg₂₃_eq_HKF₅_d]

theorem thetaHKSeg₁₈_eq_HKD₈_d (R R' S S' : B) : cyclicShiftThetaHKSeg₁₈ R R' S S' = cyclicShiftThetaHKD₈ R R' S S' := by
  rw [thetaHKSeg₁₈_eq_HKL₃₇_cut, thetaHKL₃₇_eq_HKD₈]

/-- `HKSeg₁₉` with `HKSeg₁₈` replaced by `HKD₈`. -/
def cyclicShiftThetaHKD₉ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKD₈ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₉_eq_HKD₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₉ R R' S S' = cyclicShiftThetaHKD₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₉ cyclicShiftThetaHKD₉
  rw [thetaHKSeg₁₈_eq_HKD₈_d]

/-- `HKSeg₂₀` with `HKSeg₁₉` replaced by `HKD₉`. -/
def cyclicShiftThetaHKD₁₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKD₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₂₀_eq_HKD₁₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₀ R R' S S' = cyclicShiftThetaHKD₁₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₀ cyclicShiftThetaHKD₁₀
  rw [thetaHKSeg₁₉_eq_HKD₉]

/-- `HKSeg₂₁` with `HKSeg₂₀` replaced by `HKD₁₀`. -/
def cyclicShiftThetaHKD₁₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₂₁_eq_HKD₁₁ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₁ R R' S S' = cyclicShiftThetaHKD₁₁ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₁ cyclicShiftThetaHKD₁₁
  rw [thetaHKSeg₂₀_eq_HKD₁₀]

/-- `HKF₄` with `HKSeg₂₁` replaced by `HKD₁₁`. -/
def cyclicShiftThetaHKD₁₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₁ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₄_eq_HKD₁₂ (R R' S S' : B) : cyclicShiftThetaHKF₄ R R' S S' = cyclicShiftThetaHKD₁₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₄ cyclicShiftThetaHKD₁₂
  rw [thetaHKSeg₂₁_eq_HKD₁₁]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₂₇ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₄` cut into segments. -/
def cyclicShiftThetaHKL₃₈ (R R' S S' : B) :
    braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assocInv R (S ⊗ S') R' ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) (braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (cyclicShiftThetaHKSeg₂₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₂₄_eq_HKL₃₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₄ R R' S S' = cyclicShiftThetaHKL₃₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₄ cyclicShiftThetaHKL₃₈ cyclicShiftThetaHKSeg₂₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₂₄_eq_HKL₃₈_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₂₄ R R' S S' = cyclicShiftThetaHKL₃₈ R R' S S' := by
  rw [thetaHKSeg₂₄_eq_HKL₃₈]

/-- `HKD₈` with `HKSeg₂₄` cut into segments. -/
def cyclicShiftThetaHKL₃₉ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₅ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₃₈ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₅ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₈_eq_HKL₃₉ (R R' S S' : B) : cyclicShiftThetaHKD₈ R R' S S' = cyclicShiftThetaHKL₃₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₈ cyclicShiftThetaHKL₃₉
  rw [thetaHKSeg₂₄_eq_HKL₃₈_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₃ (R R' S S' : B) := (assocCounit R (S ⊗ S') R') ≪≫ ((assocCounit R (S ⊗ S') R').symm)

theorem thetaHKPairC₃_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆g (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPairC₃ R R' S S') (braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₇ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₅ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₃₉_eq_HKF₆g (R R' S S' : B) : cyclicShiftThetaHKL₃₉ R R' S S' = cyclicShiftThetaHKF₆g R R' S S' := by
  unfold cyclicShiftThetaHKL₃₉ cyclicShiftThetaHKF₆g cyclicShiftThetaHKF₅ cyclicShiftThetaHKPair₃x cyclicShiftThetaHKL₃₈ cyclicShiftThetaHKPairC₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 3. -/
def cyclicShiftThetaHKF₆ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₂ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R')) (braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₇ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₅ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₆g_eq_HKF₆ (R R' S S' : B) : cyclicShiftThetaHKF₆g R R' S S' = cyclicShiftThetaHKF₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₆g cyclicShiftThetaHKF₆
  rw [thetaHKPairC₃_eq]

theorem thetaHKD₈_eq_HKF₆_d (R R' S S' : B) : cyclicShiftThetaHKD₈ R R' S S' = cyclicShiftThetaHKF₆ R R' S S' := by
  rw [thetaHKD₈_eq_HKL₃₉, thetaHKL₃₉_eq_HKF₆g, thetaHKF₆g_eq_HKF₆]

/-- `HKD₉` with `HKD₈` replaced by `HKF₆`. -/
def cyclicShiftThetaHKD₁₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKF₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉_eq_HKD₁₃ (R R' S S' : B) : cyclicShiftThetaHKD₉ R R' S S' = cyclicShiftThetaHKD₁₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₉ cyclicShiftThetaHKD₁₃
  rw [thetaHKD₈_eq_HKF₆_d]

/-- `HKD₁₀` with `HKD₉` replaced by `HKD₁₃`. -/
def cyclicShiftThetaHKD₁₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKD₁₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀_eq_HKD₁₄ (R R' S S' : B) : cyclicShiftThetaHKD₁₀ R R' S S' = cyclicShiftThetaHKD₁₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀ cyclicShiftThetaHKD₁₄
  rw [thetaHKD₉_eq_HKD₁₃]

/-- `HKD₁₁` with `HKD₁₀` replaced by `HKD₁₄`. -/
def cyclicShiftThetaHKD₁₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₁_eq_HKD₁₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₁ R R' S S' = cyclicShiftThetaHKD₁₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₁ cyclicShiftThetaHKD₁₅
  rw [thetaHKD₁₀_eq_HKD₁₄]

/-- `HKD₁₂` with `HKD₁₁` replaced by `HKD₁₅`. -/
def cyclicShiftThetaHKD₁₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₂_eq_HKD₁₆ (R R' S S' : B) : cyclicShiftThetaHKD₁₂ R R' S S' = cyclicShiftThetaHKD₁₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₂ cyclicShiftThetaHKD₁₆
  rw [thetaHKD₁₁_eq_HKD₁₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₂₈ (R R' S S' : B) :
    (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((slideAssocHexR R S S' R').symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ((assocUnit S (S' ⊗ R') R).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₂` cut into segments. -/
def cyclicShiftThetaHKL₄₀ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≅
      assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₂₈ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₂₂_eq_HKL₄₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₂ R R' S S' = cyclicShiftThetaHKL₄₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₂ cyclicShiftThetaHKL₄₀ cyclicShiftThetaHKSeg₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₂₂_eq_HKL₄₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₂₂ R R' S S' = cyclicShiftThetaHKL₄₀ R R' S S' := by
  rw [thetaHKSeg₂₂_eq_HKL₄₀]

/-- `HKF₆` with `HKSeg₂₂` cut into segments. -/
def cyclicShiftThetaHKL₄₁ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKL₄₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R')) (braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₇ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₅ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₆_eq_HKL₄₁ (R R' S S' : B) : cyclicShiftThetaHKF₆ R R' S S' = cyclicShiftThetaHKL₄₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₆ cyclicShiftThetaHKL₄₁
  rw [thetaHKSeg₂₂_eq_HKL₄₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₂₉ (R R' S S' : B) :
    assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≅
      (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R') ((whiskerRightIso (tensorIdRight (braid S S') R R') (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≪≫ braidInterchange S R S' R' ≪≫ whiskerLeftIso (𝟙 (S ⊗ S') ⊗ₘ braid R R') (tensorIdRight (braid S S') R' R).symm).symm) ≪⊗≫
    whiskerRightIso ((assocNat (braid S S') (𝟙 R) (𝟙 R')).symm) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit S S' R) R') (((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₀ (R R' S S' : B) :
    (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S S') R').symm) ((braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (tensorRightIso₃₃ (hexR R S S') R') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S S') R') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexRVar₁TensorRight R S' S R').symm) (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) ((hexR R (S' ⊗ S) R').symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₅` cut into segments. -/
def cyclicShiftThetaHKL₄₂ (R R' S S' : B) :
    (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₂₉ R R' S S') ≪⊗≫
    cyclicShiftThetaHKSeg₃₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₂₅_eq_HKL₄₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₅ R R' S S' = cyclicShiftThetaHKL₄₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₅ cyclicShiftThetaHKL₄₂ hexRVar₁TensorRight cyclicShiftThetaHKSeg₂₉ cyclicShiftThetaHKSeg₃₀ hexRVar₁TensorRight varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₂₅_eq_HKL₄₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₂₅ R R' S S' = cyclicShiftThetaHKL₄₂ R R' S S' := by
  rw [thetaHKSeg₂₅_eq_HKL₄₂]

/-- `HKF₆` with `HKSeg₂₅` cut into segments. -/
def cyclicShiftThetaHKL₄₃ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKL₄₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R')) (braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₂₇ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKL₄₂ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₄₁_eq_HKL₄₃ (R R' S S' : B) : cyclicShiftThetaHKL₄₁ R R' S S' = cyclicShiftThetaHKL₄₃ R R' S S' := by
  unfold cyclicShiftThetaHKL₄₁ cyclicShiftThetaHKL₄₃
  rw [thetaHKSeg₂₅_eq_HKL₄₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₄Y (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄ (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₄Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₄Y R R' S S') ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') _

theorem thetaHKPair₄_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄ R R' S S' = cyclicShiftThetaHKPair₄x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇g (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKPair₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₀ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₄₃_eq_HKF₇g (R R' S S' : B) : cyclicShiftThetaHKL₄₃ R R' S S' = cyclicShiftThetaHKF₇g R R' S S' := by
  unfold cyclicShiftThetaHKL₄₃ cyclicShiftThetaHKF₇g cyclicShiftThetaHKL₄₀ cyclicShiftThetaHKL₄₂ cyclicShiftThetaHKPair₄ cyclicShiftThetaHKPair₄Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 4. -/
def cyclicShiftThetaHKF₇ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKPair₄x R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₀ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₇g_eq_HKF₇ (R R' S S' : B) : cyclicShiftThetaHKF₇g R R' S S' = cyclicShiftThetaHKF₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₇g cyclicShiftThetaHKF₇
  rw [thetaHKPair₄_eq]

theorem thetaHKF₆_eq_HKF₇_d (R R' S S' : B) : cyclicShiftThetaHKF₆ R R' S S' = cyclicShiftThetaHKF₇ R R' S S' := by
  rw [thetaHKF₆_eq_HKL₄₁, thetaHKL₄₁_eq_HKL₄₃, thetaHKL₄₃_eq_HKF₇g, thetaHKF₇g_eq_HKF₇]

/-- `HKD₁₃` with `HKF₆` replaced by `HKF₇`. -/
def cyclicShiftThetaHKD₁₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKF₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₃_eq_HKD₁₇ (R R' S S' : B) : cyclicShiftThetaHKD₁₃ R R' S S' = cyclicShiftThetaHKD₁₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₃ cyclicShiftThetaHKD₁₇
  rw [thetaHKF₆_eq_HKF₇_d]

/-- `HKD₁₄` with `HKD₁₃` replaced by `HKD₁₇`. -/
def cyclicShiftThetaHKD₁₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKD₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₄_eq_HKD₁₈ (R R' S S' : B) : cyclicShiftThetaHKD₁₄ R R' S S' = cyclicShiftThetaHKD₁₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₄ cyclicShiftThetaHKD₁₈
  rw [thetaHKD₁₃_eq_HKD₁₇]

/-- `HKD₁₅` with `HKD₁₄` replaced by `HKD₁₈`. -/
def cyclicShiftThetaHKD₁₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅_eq_HKD₁₉ (R R' S S' : B) : cyclicShiftThetaHKD₁₅ R R' S S' = cyclicShiftThetaHKD₁₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅ cyclicShiftThetaHKD₁₉
  rw [thetaHKD₁₄_eq_HKD₁₈]

/-- `HKD₁₆` with `HKD₁₅` replaced by `HKD₁₉`. -/
def cyclicShiftThetaHKD₂₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆_eq_HKD₂₀ (R R' S S' : B) : cyclicShiftThetaHKD₁₆ R R' S S' = cyclicShiftThetaHKD₂₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆ cyclicShiftThetaHKD₂₀
  rw [thetaHKD₁₅_eq_HKD₁₉]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₁ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (tensorRightIso₃₃ (hexR R S S') R') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S S') R') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexRVar₁TensorRight R S' S R').symm) (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) ((hexR R (S' ⊗ S) R').symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₀` cut into segments. -/
def cyclicShiftThetaHKL₄₄ (R R' S S' : B) :
    (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S S') R').symm) ((braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    cyclicShiftThetaHKSeg₃₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₃₀_eq_HKL₄₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₀ R R' S S' = cyclicShiftThetaHKL₄₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₀ cyclicShiftThetaHKL₄₄ cyclicShiftThetaHKSeg₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₀_eq_HKL₄₄_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₀ R R' S S' = cyclicShiftThetaHKL₄₄ R R' S S' := by
  rw [thetaHKSeg₃₀_eq_HKL₄₄]

/-- `HKF₇` with `HKSeg₃₀` cut into segments. -/
def cyclicShiftThetaHKL₄₅ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKPair₄x R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKL₄₄ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₇_eq_HKL₄₅ (R R' S S' : B) : cyclicShiftThetaHKF₇ R R' S S' = cyclicShiftThetaHKL₄₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₇ cyclicShiftThetaHKL₄₅
  rw [thetaHKSeg₃₀_eq_HKL₄₄_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₄ (R R' S S' : B) := (whiskerRightEquivCounit (assocCounit R S S') R') ≪≫ ((whiskerRightEquivCounit (assocCounit R S S') R').symm)

theorem thetaHKPairC₄_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₄ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₈g (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKPairC₄ R R' S S') ((braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₄₅_eq_HKF₈g (R R' S S' : B) : cyclicShiftThetaHKL₄₅ R R' S S' = cyclicShiftThetaHKF₈g R R' S S' := by
  unfold cyclicShiftThetaHKL₄₅ cyclicShiftThetaHKF₈g cyclicShiftThetaHKPair₄x cyclicShiftThetaHKL₄₄ cyclicShiftThetaHKPairC₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 4. -/
def cyclicShiftThetaHKF₈ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (Iso.refl ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R'))) ((braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₈g_eq_HKF₈ (R R' S S' : B) : cyclicShiftThetaHKF₈g R R' S S' = cyclicShiftThetaHKF₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₈g cyclicShiftThetaHKF₈
  rw [thetaHKPairC₄_eq]

theorem thetaHKF₇_eq_HKF₈_d (R R' S S' : B) : cyclicShiftThetaHKF₇ R R' S S' = cyclicShiftThetaHKF₈ R R' S S' := by
  rw [thetaHKF₇_eq_HKL₄₅, thetaHKL₄₅_eq_HKF₈g, thetaHKF₈g_eq_HKF₈]

/-- `HKD₁₇` with `HKF₇` replaced by `HKF₈`. -/
def cyclicShiftThetaHKD₂₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKF₈ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇_eq_HKD₂₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₇ R R' S S' = cyclicShiftThetaHKD₂₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇ cyclicShiftThetaHKD₂₁
  rw [thetaHKF₇_eq_HKF₈_d]

/-- `HKD₁₈` with `HKD₁₇` replaced by `HKD₂₁`. -/
def cyclicShiftThetaHKD₂₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKD₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₈_eq_HKD₂₂ (R R' S S' : B) : cyclicShiftThetaHKD₁₈ R R' S S' = cyclicShiftThetaHKD₂₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₈ cyclicShiftThetaHKD₂₂
  rw [thetaHKD₁₇_eq_HKD₂₁]

/-- `HKD₁₉` with `HKD₁₈` replaced by `HKD₂₂`. -/
def cyclicShiftThetaHKD₂₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₂₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₉_eq_HKD₂₃ (R R' S S' : B) : cyclicShiftThetaHKD₁₉ R R' S S' = cyclicShiftThetaHKD₂₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₉ cyclicShiftThetaHKD₂₃
  rw [thetaHKD₁₈_eq_HKD₂₂]

/-- `HKD₂₀` with `HKD₁₉` replaced by `HKD₂₃`. -/
def cyclicShiftThetaHKD₂₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₂₃ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₀_eq_HKD₂₄ (R R' S S' : B) : cyclicShiftThetaHKD₂₀ R R' S S' = cyclicShiftThetaHKD₂₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₀ cyclicShiftThetaHKD₂₄
  rw [thetaHKD₁₉_eq_HKD₂₃]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₂ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (assocNat (𝟙 R) (braid S S') (𝟙 R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((assocUnit (S' ⊗ S) R' R).symm) ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit R (S' ⊗ S) R').symm) (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₃ (R R' S S' : B) :
    assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≅
      𝟙 (R ⊗ ((S' ⊗ S) ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R')) ≪⊗≫
    assocCounit R (S' ⊗ S) R' ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₆` cut into segments. -/
def cyclicShiftThetaHKL₄₆ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R'))) ((assocUnit S' (S ⊗ R') R).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₂₆_eq_HKL₄₆ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₆ R R' S S' = cyclicShiftThetaHKL₄₆ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₆ cyclicShiftThetaHKL₄₆ slideAssocFree cyclicShiftThetaHKSeg₃₂ cyclicShiftThetaHKSeg₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₂₆_eq_HKL₄₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₂₆ R R' S S' = cyclicShiftThetaHKL₄₆ R R' S S' := by
  rw [thetaHKSeg₂₆_eq_HKL₄₆]

/-- `HKF₈` with `HKSeg₂₆` cut into segments. -/
def cyclicShiftThetaHKL₄₇ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (Iso.refl ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R'))) ((braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKL₄₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₈_eq_HKL₄₇ (R R' S S' : B) : cyclicShiftThetaHKF₈ R R' S S' = cyclicShiftThetaHKL₄₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₈ cyclicShiftThetaHKL₄₇
  rw [thetaHKSeg₂₆_eq_HKL₄₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₄ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₃₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKF₈` cut into segments. -/
def cyclicShiftThetaHKL₄₈ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R'))) ((assocUnit S' (S ⊗ R') R).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₄₇_eq_HKL₄₈ (R R' S S' : B) : cyclicShiftThetaHKL₄₇ R R' S S' = cyclicShiftThetaHKL₄₈ R R' S S' := by
  unfold cyclicShiftThetaHKL₄₇ cyclicShiftThetaHKL₄₈ cyclicShiftThetaHKL₄₆ cyclicShiftThetaHKSeg₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₈_eq_HKL₄₈_cut (R R' S S' : B) : cyclicShiftThetaHKF₈ R R' S S' = cyclicShiftThetaHKL₄₈ R R' S S' := by
  rw [thetaHKF₈_eq_HKL₄₇, thetaHKL₄₇_eq_HKL₄₈]

/-- `HKD₂₁` with `HKF₈` cut into segments. -/
def cyclicShiftThetaHKL₄₉ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKL₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₁_eq_HKL₄₉ (R R' S S' : B) : cyclicShiftThetaHKD₂₁ R R' S S' = cyclicShiftThetaHKL₄₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₁ cyclicShiftThetaHKL₄₉
  rw [thetaHKF₈_eq_HKL₄₈_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₅Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    cyclicShiftThetaHJSeg₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₅ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (braid R (S' ⊗ (S ⊗ R'))) ((assocUnit S' (S ⊗ R') R).symm)) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₅Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₅x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₅Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (braid R (S' ⊗ (S ⊗ R'))) ((assocUnit S' (S ⊗ R') R).symm))

theorem thetaHKPair₅_eq (R R' S S' : B) : cyclicShiftThetaHKPair₅ R R' S S' = cyclicShiftThetaHKPair₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₄ R R' S S') ≪⊗≫
    cyclicShiftThetaHKPair₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₄₉_eq_HKF₉g (R R' S S' : B) : cyclicShiftThetaHKL₄₉ R R' S S' = cyclicShiftThetaHKF₉g R R' S S' := by
  unfold cyclicShiftThetaHKL₄₉ cyclicShiftThetaHKF₉g cyclicShiftThetaHKL₄₈ cyclicShiftThetaHKPair₅ cyclicShiftThetaHKPair₅Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 5. -/
def cyclicShiftThetaHKF₉ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₄ R R' S S') ≪⊗≫
    cyclicShiftThetaHKPair₅x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₉g_eq_HKF₉ (R R' S S' : B) : cyclicShiftThetaHKF₉g R R' S S' = cyclicShiftThetaHKF₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₉g cyclicShiftThetaHKF₉
  rw [thetaHKPair₅_eq]

theorem thetaHKD₂₁_eq_HKF₉_d (R R' S S' : B) : cyclicShiftThetaHKD₂₁ R R' S S' = cyclicShiftThetaHKF₉ R R' S S' := by
  rw [thetaHKD₂₁_eq_HKL₄₉, thetaHKL₄₉_eq_HKF₉g, thetaHKF₉g_eq_HKF₉]

/-- `HKD₂₂` with `HKD₂₁` replaced by `HKF₉`. -/
def cyclicShiftThetaHKD₂₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKF₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₂_eq_HKD₂₅ (R R' S S' : B) : cyclicShiftThetaHKD₂₂ R R' S S' = cyclicShiftThetaHKD₂₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₂ cyclicShiftThetaHKD₂₅
  rw [thetaHKD₂₁_eq_HKF₉_d]

/-- `HKD₂₃` with `HKD₂₂` replaced by `HKD₂₅`. -/
def cyclicShiftThetaHKD₂₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₂₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₃_eq_HKD₂₆ (R R' S S' : B) : cyclicShiftThetaHKD₂₃ R R' S S' = cyclicShiftThetaHKD₂₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₃ cyclicShiftThetaHKD₂₆
  rw [thetaHKD₂₂_eq_HKD₂₅]

/-- `HKD₂₄` with `HKD₂₃` replaced by `HKD₂₆`. -/
def cyclicShiftThetaHKD₂₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₂₆ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₄_eq_HKD₂₇ (R R' S S' : B) : cyclicShiftThetaHKD₂₄ R R' S S' = cyclicShiftThetaHKD₂₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₄ cyclicShiftThetaHKD₂₇
  rw [thetaHKD₂₃_eq_HKD₂₆]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₅Y R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKF₉` cut into segments. -/
def cyclicShiftThetaHKL₅₀ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₅ R R' S S' ≪⊗≫
    whiskerLeftIso (braid R (S' ⊗ (S ⊗ R'))) ((assocUnit S' (S ⊗ R') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉_eq_HKL₅₀ (R R' S S' : B) : cyclicShiftThetaHKF₉ R R' S S' = cyclicShiftThetaHKL₅₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₉ cyclicShiftThetaHKL₅₀ cyclicShiftThetaHKPair₅x cyclicShiftThetaHKSeg₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₉_eq_HKL₅₀_cut (R R' S S' : B) : cyclicShiftThetaHKF₉ R R' S S' = cyclicShiftThetaHKL₅₀ R R' S S' := by
  rw [thetaHKF₉_eq_HKL₅₀]

/-- `HKD₂₅` with `HKF₉` cut into segments. -/
def cyclicShiftThetaHKL₅₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKL₅₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₅_eq_HKL₅₁ (R R' S S' : B) : cyclicShiftThetaHKD₂₅ R R' S S' = cyclicShiftThetaHKL₅₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₅ cyclicShiftThetaHKL₅₁
  rw [thetaHKF₉_eq_HKL₅₀_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₅ (R R' S S' : B) := ((assocUnit S' (S ⊗ R') R).symm) ≪≫ (assocUnit S' (S ⊗ R') R)

theorem thetaHKPairC₅_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₅ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₀g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKSeg₃₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (cyclicShiftThetaHKPairC₅ R R' S S') ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₅₁_eq_HKF₁₀g (R R' S S' : B) : cyclicShiftThetaHKL₅₁ R R' S S' = cyclicShiftThetaHKF₁₀g R R' S S' := by
  unfold cyclicShiftThetaHKL₅₁ cyclicShiftThetaHKF₁₀g cyclicShiftThetaHKL₅₀ cyclicShiftThetaHKPairC₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 5. -/
def cyclicShiftThetaHKF₁₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKSeg₃₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (Iso.refl (assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₀g_eq_HKF₁₀ (R R' S S' : B) : cyclicShiftThetaHKF₁₀g R R' S S' = cyclicShiftThetaHKF₁₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₀g cyclicShiftThetaHKF₁₀
  rw [thetaHKPairC₅_eq]

theorem thetaHKD₂₅_eq_HKF₁₀_d (R R' S S' : B) : cyclicShiftThetaHKD₂₅ R R' S S' = cyclicShiftThetaHKF₁₀ R R' S S' := by
  rw [thetaHKD₂₅_eq_HKL₅₁, thetaHKL₅₁_eq_HKF₁₀g, thetaHKF₁₀g_eq_HKF₁₀]

/-- `HKD₂₆` with `HKD₂₅` replaced by `HKF₁₀`. -/
def cyclicShiftThetaHKD₂₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₆_eq_HKD₂₈ (R R' S S' : B) : cyclicShiftThetaHKD₂₆ R R' S S' = cyclicShiftThetaHKD₂₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₆ cyclicShiftThetaHKD₂₈
  rw [thetaHKD₂₅_eq_HKF₁₀_d]

/-- `HKD₂₇` with `HKD₂₆` replaced by `HKD₂₈`. -/
def cyclicShiftThetaHKD₂₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₂₈ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₇_eq_HKD₂₉ (R R' S S' : B) : cyclicShiftThetaHKD₂₇ R R' S S' = cyclicShiftThetaHKD₂₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₇ cyclicShiftThetaHKD₂₉
  rw [thetaHKD₂₆_eq_HKD₂₈]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₆ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (assocNat (𝟙 R) (braid S S') (𝟙 R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((assocUnit (S' ⊗ S) R' R).symm) ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit R (S' ⊗ S) R').symm) (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₂` cut into segments. -/
def cyclicShiftThetaHKL₅₂ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
