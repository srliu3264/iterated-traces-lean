import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26d

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 5 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 8: slide assocUnit (S' ⊗ S) R' R after, then cancel; cancel (assocCounit (S' ⊗ S) R' R).symm with step 75 (right, 1 runs)
* reduction step 9: exchange blocks [45,64) and [64,65) (L) to enable a cancellation
* reduction step 10: cancel assocCounit R (S' ⊗ S) R' with step 46 (right, 1 runs)
* reduction step 11: exchange blocks [8,9) and [9,10) (R) to enable a cancellation

Continued in Region6fT26f.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₃_eq_HKF₁₆g (R R' S S' : B) : cyclicShiftThetaHKSeg₃ R R' S S' = cyclicShiftThetaHKF₁₆g R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃ cyclicShiftThetaHKF₁₆g pentRev fullMate compUnit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 8. -/
def cyclicShiftThetaHKF₁₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (whiskerRightIso (assocUnit S' S (R' ⊗ R)) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S' S R') R) (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R)))) (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₆g_eq_HKF₁₆ (R R' S S' : B) : cyclicShiftThetaHKF₁₆g R R' S S' = cyclicShiftThetaHKF₁₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₆g cyclicShiftThetaHKF₁₆
  rw [show whiskerRightIso (assocUnit (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) = λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) (assocUnit_assocCounit_left (S' ⊗ S) R' R)]

theorem thetaHKSeg₃_eq_HKF₁₆_d (R R' S S' : B) : cyclicShiftThetaHKSeg₃ R R' S S' = cyclicShiftThetaHKF₁₆ R R' S S' := by
  rw [thetaHKSeg₃_eq_HKF₁₆g, thetaHKF₁₆g_eq_HKF₁₆]

/-- `HKF₁₅` with `HKSeg₃` replaced by `HKF₁₆`. -/
def cyclicShiftThetaHKD₃₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇Y R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₆ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₅_eq_HKD₃₆ (R R' S S' : B) : cyclicShiftThetaHKF₁₅ R R' S S' = cyclicShiftThetaHKD₃₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₅ cyclicShiftThetaHKD₃₆
  rw [thetaHKSeg₃_eq_HKF₁₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (whiskerRightIso (assocUnit S' S (R' ⊗ R)) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S' S R') R) (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R)))) (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- `HKF₁₆` cut into segments. -/
def cyclicShiftThetaHKL₇₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (cyclicShiftThetaHKSeg₄₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₁₆_eq_HKL₇₆ (R R' S S' : B) : cyclicShiftThetaHKF₁₆ R R' S S' = cyclicShiftThetaHKL₇₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₆ cyclicShiftThetaHKL₇₆ cyclicShiftThetaHKSeg₄₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₁₆_eq_HKL₇₆_cut (R R' S S' : B) : cyclicShiftThetaHKF₁₆ R R' S S' = cyclicShiftThetaHKL₇₆ R R' S S' := by
  rw [thetaHKF₁₆_eq_HKL₇₆]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₈Y (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S' S R') R) (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R)))) (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₈ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₈Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₈x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₈Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit (S' ⊗ S) R' R).symm)

theorem thetaHKPair₈_eq (R R' S S' : B) : cyclicShiftThetaHKPair₈ R R' S S' = cyclicShiftThetaHKPair₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₇g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₄₆_eq_HKF₁₇g (R R' S S' : B) : cyclicShiftThetaHKSeg₄₆ R R' S S' = cyclicShiftThetaHKF₁₇g R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₆ cyclicShiftThetaHKF₁₇g cyclicShiftThetaHKPair₈ cyclicShiftThetaHKPair₈Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 8. -/
def cyclicShiftThetaHKF₁₇ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₈x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₇g_eq_HKF₁₇ (R R' S S' : B) : cyclicShiftThetaHKF₁₇g R R' S S' = cyclicShiftThetaHKF₁₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₇g cyclicShiftThetaHKF₁₇
  rw [thetaHKPair₈_eq]

theorem thetaHKSeg₄₆_eq_HKF₁₇_d (R R' S S' : B) : cyclicShiftThetaHKSeg₄₆ R R' S S' = cyclicShiftThetaHKF₁₇ R R' S S' := by
  rw [thetaHKSeg₄₆_eq_HKF₁₇g, thetaHKF₁₇g_eq_HKF₁₇]

/-- `HKL₇₆` with `HKSeg₄₆` replaced by `HKF₁₇`. -/
def cyclicShiftThetaHKD₃₇ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (cyclicShiftThetaHKF₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKL₇₆_eq_HKD₃₇ (R R' S S' : B) : cyclicShiftThetaHKL₇₆ R R' S S' = cyclicShiftThetaHKD₃₇ R R' S S' := by
  unfold cyclicShiftThetaHKL₇₆ cyclicShiftThetaHKD₃₇
  rw [thetaHKSeg₄₆_eq_HKF₁₇_d]

theorem thetaHKF₁₆_eq_HKD₃₇_d (R R' S S' : B) : cyclicShiftThetaHKF₁₆ R R' S S' = cyclicShiftThetaHKD₃₇ R R' S S' := by
  rw [thetaHKF₁₆_eq_HKL₇₆_cut, thetaHKL₇₆_eq_HKD₃₇]

/-- `HKD₃₆` with `HKF₁₆` replaced by `HKD₃₇`. -/
def cyclicShiftThetaHKD₃₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇Y R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKD₃₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₆_eq_HKD₃₈ (R R' S S' : B) : cyclicShiftThetaHKD₃₆ R R' S S' = cyclicShiftThetaHKD₃₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₆ cyclicShiftThetaHKD₃₈
  rw [thetaHKF₁₆_eq_HKD₃₇_d]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₈ (R R' S S' : B) := ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (assocCounit (S' ⊗ S) R' R)

theorem thetaHKPairC₈_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₈g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (cyclicShiftThetaHKPair₈Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (cyclicShiftThetaHKPairC₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKD₃₇_eq_HKF₁₈g (R R' S S' : B) : cyclicShiftThetaHKD₃₇ R R' S S' = cyclicShiftThetaHKF₁₈g R R' S S' := by
  unfold cyclicShiftThetaHKD₃₇ cyclicShiftThetaHKF₁₈g cyclicShiftThetaHKF₁₇ cyclicShiftThetaHKPair₈x cyclicShiftThetaHKPairC₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 8. -/
def cyclicShiftThetaHKF₁₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (cyclicShiftThetaHKPair₈Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₈g_eq_HKF₁₈ (R R' S S' : B) : cyclicShiftThetaHKF₁₈g R R' S S' = cyclicShiftThetaHKF₁₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₈g cyclicShiftThetaHKF₁₈
  rw [thetaHKPairC₈_eq]

theorem thetaHKD₃₇_eq_HKF₁₈_d (R R' S S' : B) : cyclicShiftThetaHKD₃₇ R R' S S' = cyclicShiftThetaHKF₁₈ R R' S S' := by
  rw [thetaHKD₃₇_eq_HKF₁₈g, thetaHKF₁₈g_eq_HKF₁₈]

/-- `HKD₃₈` with `HKD₃₇` replaced by `HKF₁₈`. -/
def cyclicShiftThetaHKD₃₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇Y R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₈_eq_HKD₃₉ (R R' S S' : B) : cyclicShiftThetaHKD₃₈ R R' S S' = cyclicShiftThetaHKD₃₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₈ cyclicShiftThetaHKD₃₉
  rw [thetaHKD₃₇_eq_HKF₁₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₇ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (assocNat (𝟙 R) (braid S S') (𝟙 R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₈ (R R' S S' : B) :
    braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (S' ⊗ S) R').symm) (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₆` cut into segments. -/
def cyclicShiftThetaHKL₇₇ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₇ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₄₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₃₆_eq_HKL₇₇ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₆ R R' S S' = cyclicShiftThetaHKL₇₇ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₆ cyclicShiftThetaHKL₇₇ cyclicShiftThetaHKSeg₄₇ cyclicShiftThetaHKSeg₄₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₆_eq_HKL₇₇_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₆ R R' S S' = cyclicShiftThetaHKL₇₇ R R' S S' := by
  rw [thetaHKSeg₃₆_eq_HKL₇₇]

/-- `HKSeg₃₇` with `HKSeg₃₆` cut into segments. -/
def cyclicShiftThetaHKL₇₈ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKL₇₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₃₇_eq_HKL₇₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₇ R R' S S' = cyclicShiftThetaHKL₇₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₇ cyclicShiftThetaHKL₇₈
  rw [thetaHKSeg₃₆_eq_HKL₇₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₉ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₇ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₇` cut into segments. -/
def cyclicShiftThetaHKL₇₉ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₉ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₄₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₇₈_eq_HKL₇₉ (R R' S S' : B) : cyclicShiftThetaHKL₇₈ R R' S S' = cyclicShiftThetaHKL₇₉ R R' S S' := by
  unfold cyclicShiftThetaHKL₇₈ cyclicShiftThetaHKL₇₉ cyclicShiftThetaHKL₇₇ cyclicShiftThetaHKSeg₄₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₇_eq_HKL₇₉_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₇ R R' S S' = cyclicShiftThetaHKL₇₉ R R' S S' := by
  rw [thetaHKSeg₃₇_eq_HKL₇₈, thetaHKL₇₈_eq_HKL₇₉]

/-- `HKSeg₄₄` with `HKSeg₃₇` cut into segments. -/
def cyclicShiftThetaHKL₈₀ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₄₄_eq_HKL₈₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₄ R R' S S' = cyclicShiftThetaHKL₈₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₄ cyclicShiftThetaHKL₈₀
  rw [thetaHKSeg₃₇_eq_HKL₇₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₀ (R R' S S' : B) :
    braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₄₈ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₄` cut into segments. -/
def cyclicShiftThetaHKL₈₁ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₉ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₅₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₈₀_eq_HKL₈₁ (R R' S S' : B) : cyclicShiftThetaHKL₈₀ R R' S S' = cyclicShiftThetaHKL₈₁ R R' S S' := by
  unfold cyclicShiftThetaHKL₈₀ cyclicShiftThetaHKL₈₁ cyclicShiftThetaHKL₇₉ cyclicShiftThetaHKSeg₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₄_eq_HKL₈₁_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₄ R R' S S' = cyclicShiftThetaHKL₈₁ R R' S S' := by
  rw [thetaHKSeg₄₄_eq_HKL₈₀, thetaHKL₈₀_eq_HKL₈₁]

/-- `HKPair₇Y` with `HKSeg₄₄` cut into segments. -/
def cyclicShiftThetaHKL₈₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHKL₈₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKPair₇Y_eq_HKL₈₂ (R R' S S' : B) : cyclicShiftThetaHKPair₇Y R R' S S' = cyclicShiftThetaHKL₈₂ R R' S S' := by
  unfold cyclicShiftThetaHKPair₇Y cyclicShiftThetaHKL₈₂
  rw [thetaHKSeg₄₄_eq_HKL₈₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKPair₇Y` cut into segments. -/
def cyclicShiftThetaHKL₈₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₁ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₅₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₈₂_eq_HKL₈₃ (R R' S S' : B) : cyclicShiftThetaHKL₈₂ R R' S S' = cyclicShiftThetaHKL₈₃ R R' S S' := by
  unfold cyclicShiftThetaHKL₈₂ cyclicShiftThetaHKL₈₃ cyclicShiftThetaHKL₈₁ cyclicShiftThetaHKSeg₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₇Y_eq_HKL₈₃_cut (R R' S S' : B) : cyclicShiftThetaHKPair₇Y R R' S S' = cyclicShiftThetaHKL₈₃ R R' S S' := by
  rw [thetaHKPair₇Y_eq_HKL₈₂, thetaHKL₈₂_eq_HKL₈₃]

/-- `HKD₃₉` with `HKPair₇Y` cut into segments. -/
def cyclicShiftThetaHKL₈₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKL₈₃ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₉_eq_HKL₈₄ (R R' S S' : B) : cyclicShiftThetaHKD₃₉ R R' S S' = cyclicShiftThetaHKL₈₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₉ cyclicShiftThetaHKL₈₄
  rw [thetaHKPair₇Y_eq_HKL₈₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    hexR R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₅` cut into segments. -/
def cyclicShiftThetaHKL₈₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    cyclicShiftThetaHKSeg₅₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₄₅_eq_HKL₈₅ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₅ R R' S S' = cyclicShiftThetaHKL₈₅ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₅ cyclicShiftThetaHKL₈₅ cyclicShiftThetaHJSeg₂ cyclicShiftThetaHKSeg₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₅_eq_HKL₈₅_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₅ R R' S S' = cyclicShiftThetaHKL₈₅ R R' S S' := by
  rw [thetaHKSeg₄₅_eq_HKL₈₅]

/-- `HKD₃₉` with `HKSeg₄₅` cut into segments. -/
def cyclicShiftThetaHKL₈₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKL₈₃ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₈₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₈₄_eq_HKL₈₆ (R R' S S' : B) : cyclicShiftThetaHKL₈₄ R R' S S' = cyclicShiftThetaHKL₈₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₈₄ cyclicShiftThetaHKL₈₆
  rw [thetaHKSeg₄₅_eq_HKL₈₅_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₉ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKSeg₅₀ R R' S S') ≪≫ whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₉x (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKSeg₅₀ R R' S S')

theorem thetaHKPair₉_eq (R R' S S' : B) : cyclicShiftThetaHKPair₉ R R' S S' = cyclicShiftThetaHKPair₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 9 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₉g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₅₁ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPair₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₈₆_eq_HKF₁₉g (R R' S S' : B) : cyclicShiftThetaHKL₈₆ R R' S S' = cyclicShiftThetaHKF₁₉g R R' S S' := by
  unfold cyclicShiftThetaHKL₈₆ cyclicShiftThetaHKF₁₉g cyclicShiftThetaHKL₈₃ cyclicShiftThetaHKL₈₅ cyclicShiftThetaHKPair₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 9. -/
def cyclicShiftThetaHKF₁₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₅₁ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPair₉x R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₉g_eq_HKF₁₉ (R R' S S' : B) : cyclicShiftThetaHKF₁₉g R R' S S' = cyclicShiftThetaHKF₁₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₉g cyclicShiftThetaHKF₁₉
  rw [thetaHKPair₉_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (α_ _ _ _ ≪≫ varTgtFirst (whiskerRightEquivCounit (assocCounit R S S') R') (pentagonator R S S' R').symm) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R')) ≪⊗≫
    Iso.refl _

/-- `HJPair₃₂Y` cut into segments. -/
def cyclicShiftThetaHKL₈₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₅₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHJPair₃₂Y_eq_HKL₈₇ (R R' S S' : B) : cyclicShiftThetaHJPair₃₂Y R R' S S' = cyclicShiftThetaHKL₈₇ R R' S S' := by
  unfold cyclicShiftThetaHJPair₃₂Y cyclicShiftThetaHKL₈₇ cyclicShiftThetaHKSeg₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHJPair₃₂Y_eq_HKL₈₇_cut (R R' S S' : B) : cyclicShiftThetaHJPair₃₂Y R R' S S' = cyclicShiftThetaHKL₈₇ R R' S S' := by
  rw [thetaHJPair₃₂Y_eq_HKL₈₇]

/-- `HKSeg₄₀` with `HJPair₃₂Y` cut into segments. -/
def cyclicShiftThetaHKL₈₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((hexR R S (S' ⊗ R')).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₈₇ R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₄₀_eq_HKL₈₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₀ R R' S S' = cyclicShiftThetaHKL₈₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₀ cyclicShiftThetaHKL₈₈
  rw [thetaHJPair₃₂Y_eq_HKL₈₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((hexR R S (S' ⊗ R')).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₃ R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₀` cut into segments. -/
def cyclicShiftThetaHKL₈₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₅₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₈₈_eq_HKL₈₉ (R R' S S' : B) : cyclicShiftThetaHKL₈₈ R R' S S' = cyclicShiftThetaHKL₈₉ R R' S S' := by
  unfold cyclicShiftThetaHKL₈₈ cyclicShiftThetaHKL₈₉ cyclicShiftThetaHKL₈₇ cyclicShiftThetaHKSeg₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₀_eq_HKL₈₉_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₀ R R' S S' = cyclicShiftThetaHKL₈₉ R R' S S' := by
  rw [thetaHKSeg₄₀_eq_HKL₈₈, thetaHKL₈₈_eq_HKL₈₉]

/-- `HKSeg₄₁` with `HKSeg₄₀` cut into segments. -/
def cyclicShiftThetaHKL₉₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₈₉ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₄₁_eq_HKL₉₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₁ R R' S S' = cyclicShiftThetaHKL₉₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₁ cyclicShiftThetaHKL₉₀
  rw [thetaHKSeg₄₀_eq_HKL₈₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₄ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₁` cut into segments. -/
def cyclicShiftThetaHKL₉₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₅₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₉₀_eq_HKL₉₁ (R R' S S' : B) : cyclicShiftThetaHKL₉₀ R R' S S' = cyclicShiftThetaHKL₉₁ R R' S S' := by
  unfold cyclicShiftThetaHKL₉₀ cyclicShiftThetaHKL₉₁ cyclicShiftThetaHKL₈₉ cyclicShiftThetaHKSeg₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₁_eq_HKL₉₁_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₁ R R' S S' = cyclicShiftThetaHKL₉₁ R R' S S' := by
  rw [thetaHKSeg₄₁_eq_HKL₉₀, thetaHKL₉₀_eq_HKL₉₁]

/-- `HKF₁₉` with `HKSeg₄₁` cut into segments. -/
def cyclicShiftThetaHKL₉₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₉₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₅₁ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPair₉x R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₉_eq_HKL₉₂ (R R' S S' : B) : cyclicShiftThetaHKF₁₉ R R' S S' = cyclicShiftThetaHKL₉₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₉ cyclicShiftThetaHKL₉₂
  rw [thetaHKSeg₄₁_eq_HKL₉₁_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₁₀Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₅₁ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₁₀ (R R' S S' : B) := whiskerRightIso (assocCounit R (S' ⊗ S) R') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₁₀Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₁₀x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₁₀Y R R' S S') ≪≫ whiskerRightIso (assocCounit R (S' ⊗ S) R') _

theorem thetaHKPair₁₀_eq (R R' S S' : B) : cyclicShiftThetaHKPair₁₀ R R' S S' = cyclicShiftThetaHKPair₁₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₀g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₅₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPair₁₀ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₅₀ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₉₂_eq_HKF₂₀g (R R' S S' : B) : cyclicShiftThetaHKL₉₂ R R' S S' = cyclicShiftThetaHKF₂₀g R R' S S' := by
  unfold cyclicShiftThetaHKL₉₂ cyclicShiftThetaHKF₂₀g cyclicShiftThetaHKL₉₁ cyclicShiftThetaFrontFrame cyclicShiftThetaHKPair₉x cyclicShiftThetaHKPair₁₀ cyclicShiftThetaHKPair₁₀Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 10. -/
def cyclicShiftThetaHKF₂₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₅₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPair₁₀x R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₅₀ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₀g_eq_HKF₂₀ (R R' S S' : B) : cyclicShiftThetaHKF₂₀g R R' S S' = cyclicShiftThetaHKF₂₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₀g cyclicShiftThetaHKF₂₀
  rw [thetaHKPair₁₀_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₆ (R R' S S' : B) :
    assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) (assocUnit S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (slideAssocHexR R S' S R') ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₈` cut into segments. -/
def cyclicShiftThetaHKL₉₃ (R R' S S' : B) :
    braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (S' ⊗ S) R').symm) (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₅₆ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₄₈_eq_HKL₉₃ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₈ R R' S S' = cyclicShiftThetaHKL₉₃ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₈ cyclicShiftThetaHKL₉₃ cyclicShiftThetaHKSeg₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₈_eq_HKL₉₃_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₈ R R' S S' = cyclicShiftThetaHKL₉₃ R R' S S' := by
  rw [thetaHKSeg₄₈_eq_HKL₉₃]

/-- `HKSeg₅₀` with `HKSeg₄₈` cut into segments. -/
def cyclicShiftThetaHKL₉₄ (R R' S S' : B) :
    braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₉₃ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₅₀_eq_HKL₉₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₅₀ R R' S S' = cyclicShiftThetaHKL₉₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₅₀ cyclicShiftThetaHKL₉₄
  rw [thetaHKSeg₄₈_eq_HKL₉₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₇ (R R' S S' : B) :
    assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₅₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₅₀` cut into segments. -/
def cyclicShiftThetaHKL₉₅ (R R' S S' : B) :
    braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (S' ⊗ S) R').symm) (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHKSeg₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₉₄_eq_HKL₉₅ (R R' S S' : B) : cyclicShiftThetaHKL₉₄ R R' S S' = cyclicShiftThetaHKL₉₅ R R' S S' := by
  unfold cyclicShiftThetaHKL₉₄ cyclicShiftThetaHKL₉₅ cyclicShiftThetaHKL₉₃ cyclicShiftThetaHKSeg₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₅₀_eq_HKL₉₅_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₅₀ R R' S S' = cyclicShiftThetaHKL₉₅ R R' S S' := by
  rw [thetaHKSeg₅₀_eq_HKL₉₄, thetaHKL₉₄_eq_HKL₉₅]

/-- `HKF₂₀` with `HKSeg₅₀` cut into segments. -/
def cyclicShiftThetaHKL₉₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₅₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPair₁₀x R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKL₉₅ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₀_eq_HKL₉₆ (R R' S S' : B) : cyclicShiftThetaHKF₂₀ R R' S S' = cyclicShiftThetaHKL₉₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₀ cyclicShiftThetaHKL₉₆
  rw [thetaHKSeg₅₀_eq_HKL₉₅_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₉ (R R' S S' : B) := (assocCounit R (S' ⊗ S) R') ≪≫ ((assocCounit R (S' ⊗ S) R').symm)

theorem thetaHKPairC₉_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₁g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₅₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKPair₁₀Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKPairC₉ R R' S S') (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₅₇ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₉₆_eq_HKF₂₁g (R R' S S' : B) : cyclicShiftThetaHKL₉₆ R R' S S' = cyclicShiftThetaHKF₂₁g R R' S S' := by
  unfold cyclicShiftThetaHKL₉₆ cyclicShiftThetaHKF₂₁g cyclicShiftThetaHKPair₁₀x cyclicShiftThetaHKL₉₅ cyclicShiftThetaHKPairC₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 10. -/
def cyclicShiftThetaHKF₂₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₅₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKPair₁₀Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (Iso.refl (assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R')) (braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₅₇ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₁g_eq_HKF₂₁ (R R' S S' : B) : cyclicShiftThetaHKF₂₁g R R' S S' = cyclicShiftThetaHKF₂₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₁g cyclicShiftThetaHKF₂₁
  rw [thetaHKPairC₉_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₅₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKPair₁₀Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₅₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (cyclicShiftThetaHKSeg₅₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKF₂₁` cut into segments. -/
def cyclicShiftThetaHKL₉₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₅₈ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
