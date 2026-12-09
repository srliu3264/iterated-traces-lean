import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26o

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 16 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 3: slide (whiskerLeftEquivCounit S' (assocCounit R S R')).symm before, then cancel; cancel (tensorLeftIso₃₃ S' (hexR R S R')).symm with step 37 (right, 1 runs)
* **the head behind r1, r2 in elementary cells**: `cyclicShiftThetaHeadE₁`, `headG₂_omega_eq_E₁ : HeadG₂ ≪≫ Ω = HeadE₁`, `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₅_eq_HKF₉₆g (R R' S S' : B) : cyclicShiftThetaHKF₉₅ R R' S S' = cyclicShiftThetaHKF₉₆g R R' S S' := by
  unfold cyclicShiftThetaHKF₉₅ cyclicShiftThetaHKF₉₆g cyclicShiftThetaHKPair₄₈x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 3. -/
def cyclicShiftThetaHKF₉₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₆g_eq_HKF₉₆ (R R' S S' : B) : cyclicShiftThetaHKF₉₆g R R' S S' = cyclicShiftThetaHKF₉₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₆g cyclicShiftThetaHKF₉₆
  rw [show λ_ ((𝟙 S' ⊗ₘ assoc R S R')) ≪≫ (ρ_ ((𝟙 S' ⊗ₘ assoc R S R'))).symm ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R S R')) ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ≪≫ (α_ ((𝟙 S' ⊗ₘ assoc R S R')) ((𝟙 S' ⊗ₘ assocInv R S R')) ((𝟙 S' ⊗ₘ assoc R S R'))).symm = whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ assoc R S R')) from (whiskerRightIso_unit_eq_of_triangle (whiskerLeftEquivUnit S' (assocUnit R S R')) (whiskerLeftEquivCounit S' (assocCounit R S R')) (whiskerLeftEquiv_assocUnit_assocCounit_left S' R S R')).symm]

theorem thetaHKF₉₅_eq_HKF₉₆_d (R R' S S' : B) : cyclicShiftThetaHKF₉₅ R R' S S' = cyclicShiftThetaHKF₉₆ R R' S S' := by
  rw [thetaHKF₉₅_eq_HKF₉₆g, thetaHKF₉₆g_eq_HKF₉₆]

/-- `HKD₁₇₉` with `HKF₉₅` replaced by `HKF₉₆`. -/
def cyclicShiftThetaHKD₁₈₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₆ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₉_eq_HKD₁₈₀ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₉ R R' S S' = cyclicShiftThetaHKD₁₈₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₉ cyclicShiftThetaHKD₁₈₀
  rw [thetaHKF₉₅_eq_HKF₉₆_d]

/-- `HKSeg₁₄₅` cut into segments. -/
def cyclicShiftThetaHKL₂₇₂ (R R' S S' : B) :
    ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≅
      assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (pentagonator S' R S R') ≪⊗≫
    whiskerRightIso (assocNat (braid R S') (𝟙 S) (𝟙 R')) (assoc S' R (S ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (whiskerRightIso (tensorIdRight (braid R S') S R') (assoc S' R (S ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₄₅_eq_HKL₂₇₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₅ R R' S S' = cyclicShiftThetaHKL₂₇₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₄₅ cyclicShiftThetaHKL₂₇₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₄₅_eq_HKL₂₇₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₅ R R' S S' = cyclicShiftThetaHKL₂₇₂ R R' S S' := by
  rw [thetaHKSeg₁₄₅_eq_HKL₂₇₂]

/-- `HKSeg₁₄₆` with `HKSeg₁₄₅` cut into segments. -/
def cyclicShiftThetaHKL₂₇₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₂₇₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₇Y R R' S S') ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₄₆_eq_HKL₂₇₃ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₆ R R' S S' = cyclicShiftThetaHKL₂₇₃ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₄₆ cyclicShiftThetaHKL₂₇₃
  rw [thetaHKSeg₁₄₅_eq_HKL₂₇₂_cut]

/-- `HKSeg₁₄₆` cut into segments. -/
def cyclicShiftThetaHKL₂₇₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (pentagonator S' R S R') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S') (𝟙 S) (𝟙 R')) (assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (tensorIdRight (braid R S') S R') (assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (assocUnit R S' (S ⊗ R')) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (assocCounit R (S' ⊗ S) R') ((𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R'))) ≪⊗≫
    whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₇₃_eq_HKL₂₇₄ (R R' S S' : B) : cyclicShiftThetaHKL₂₇₃ R R' S S' = cyclicShiftThetaHKL₂₇₄ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₇₃ cyclicShiftThetaHKL₂₇₄ cyclicShiftThetaHKL₂₇₂ cyclicShiftThetaHKPair₄₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₄₆_eq_HKL₂₇₄_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₆ R R' S S' = cyclicShiftThetaHKL₂₇₄ R R' S S' := by
  rw [thetaHKSeg₁₄₆_eq_HKL₂₇₃, thetaHKL₂₇₃_eq_HKL₂₇₄]

/-- `HKF₉₆` with `HKSeg₁₄₆` cut into segments. -/
def cyclicShiftThetaHKL₂₇₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₂₇₄ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₆_eq_HKL₂₇₅ (R R' S S' : B) : cyclicShiftThetaHKF₉₆ R R' S S' = cyclicShiftThetaHKL₂₇₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₆ cyclicShiftThetaHKL₂₇₅
  rw [thetaHKSeg₁₄₆_eq_HKL₂₇₄_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₄₉Y (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerLeftEquivUnit S' (assocUnit R S R')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') ((𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S') (𝟙 S) (𝟙 R')) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (tensorIdRight (braid R S') S R') (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso (assocUnit R S' (S ⊗ R')) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (assocCounit R (S' ⊗ S) R') ((𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R'))) ≪⊗≫
    whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₉ (R R' S S' : B) := whiskerLeftIso _ ((tensorLeftIso₃₃ S' (hexR R S R')).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₄₉Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₉x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₄₉Y R R' S S') _ ≪≫ whiskerLeftIso _ ((tensorLeftIso₃₃ S' (hexR R S R')).symm)

theorem thetaHKPair₄₉_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₉ R R' S S' = cyclicShiftThetaHKPair₄₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₇g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    cyclicShiftThetaHKPair₄₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₇₅_eq_HKF₉₇g (R R' S S' : B) : cyclicShiftThetaHKL₂₇₅ R R' S S' = cyclicShiftThetaHKF₉₇g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₇₅ cyclicShiftThetaHKF₉₇g cyclicShiftThetaHKSeg₁₃₇ cyclicShiftThetaHKL₂₇₄ cyclicShiftThetaHKPair₄₉ cyclicShiftThetaHKPair₄₉Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 3. -/
def cyclicShiftThetaHKF₉₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    cyclicShiftThetaHKPair₄₉x R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₇g_eq_HKF₉₇ (R R' S S' : B) : cyclicShiftThetaHKF₉₇g R R' S S' = cyclicShiftThetaHKF₉₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₇g cyclicShiftThetaHKF₉₇
  rw [thetaHKPair₄₉_eq]

theorem thetaHKF₉₆_eq_HKF₉₇_d (R R' S S' : B) : cyclicShiftThetaHKF₉₆ R R' S S' = cyclicShiftThetaHKF₉₇ R R' S S' := by
  rw [thetaHKF₉₆_eq_HKL₂₇₅, thetaHKL₂₇₅_eq_HKF₉₇g, thetaHKF₉₇g_eq_HKF₉₇]

/-- `HKD₁₈₀` with `HKF₉₆` replaced by `HKF₉₇`. -/
def cyclicShiftThetaHKD₁₈₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₇ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₈₀_eq_HKD₁₈₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₈₀ R R' S S' = cyclicShiftThetaHKD₁₈₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₈₀ cyclicShiftThetaHKD₁₈₁
  rw [thetaHKF₉₆_eq_HKF₉₇_d]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₃₁ (R R' S S' : B) := ((tensorLeftIso₃₃ S' (hexR R S R')).symm) ≪≫ (tensorLeftIso₃₃ S' (hexR R S R'))

theorem thetaHKPairC₃₁_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₃₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₈g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₉Y R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKPairC₃₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₇_eq_HKF₉₈g (R R' S S' : B) : cyclicShiftThetaHKF₉₇ R R' S S' = cyclicShiftThetaHKF₉₈g R R' S S' := by
  unfold cyclicShiftThetaHKF₉₇ cyclicShiftThetaHKF₉₈g cyclicShiftThetaHKPair₄₉x cyclicShiftThetaHKPairC₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 3. -/
def cyclicShiftThetaHKF₉₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₉Y R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (Iso.refl ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₈g_eq_HKF₉₈ (R R' S S' : B) : cyclicShiftThetaHKF₉₈g R R' S S' = cyclicShiftThetaHKF₉₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₈g cyclicShiftThetaHKF₉₈
  rw [thetaHKPairC₃₁_eq]

theorem thetaHKF₉₇_eq_HKF₉₈_d (R R' S S' : B) : cyclicShiftThetaHKF₉₇ R R' S S' = cyclicShiftThetaHKF₉₈ R R' S S' := by
  rw [thetaHKF₉₇_eq_HKF₉₈g, thetaHKF₉₈g_eq_HKF₉₈]

/-- `HKD₁₈₁` with `HKF₉₇` replaced by `HKF₉₈`. -/
def cyclicShiftThetaHKD₁₈₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₈₁_eq_HKD₁₈₂ (R R' S S' : B) : cyclicShiftThetaHKD₁₈₁ R R' S S' = cyclicShiftThetaHKD₁₈₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₈₁ cyclicShiftThetaHKD₁₈₂
  rw [thetaHKF₉₇_eq_HKF₉₈_d]

/-- **The head of the Θ-half behind r1, r2, followed by Ω, in elementary cells** (`Word₀₂ ≅ MinWord`; no block crossing is left): what `HeadG₂ ≪≫ Ω` becomes when the three slides of `R` across the block are written by BRK-A′, YB-R and BRK-A and every merge `(hexR …)⁻¹` has cancelled against a split. In primitive cells (36): the frame `(pentagonator S R S' R')⁻¹` with a kill and `(assocNat (U_S, b_{R,S'}, U_{R'}))⁻¹`, a unit, `pentagonator S S' R R'`, `(assocNat (U_S, U_{S'}, b_{R,R'}))⁻¹`, `(pentagonator S S' R' R)⁻¹` with its kills, `(assocInvNat (b_{S,S'}, U_{R'}, U_R))⁻¹`, the far move `(braidInterchange S R S' R')⁻¹`, `(assocNat (b_{S,S'}, U_R, U_{R'}))⁻¹`, the Yang–Baxter `tensorRightIso₆₆ (breenFramedIsoMirror R S S') R'`, `(pentagonator S' S R R')⁻¹` with `assocNat (U_{S'}, U_S, b_{R,R'})`, the kill `whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R'` of `ν_{S',S}` in the slot `(R ⊗ −) ⊗ R'`, `assocNat (U_{S'}, b_{R,S}, U_{R'})`, `pentagonator S' R S R'`, `assocNat (b_{R,S'}, U_S, U_{R'})`, `(pentagonator R S' S R')⁻¹` with its kills, and unit constraints. -/
def cyclicShiftThetaHeadE₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKD₁₈₂_eq_HeadE₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₈₂ R R' S S' = cyclicShiftThetaHeadE₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₈₂ cyclicShiftThetaHeadE₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem headK₀_eq_E₁ (R R' S S' : B) : cyclicShiftThetaHK₀ R R' S S' = cyclicShiftThetaHeadE₁ R R' S S' := by
  rw [thetaHK₀_eq_HKD₂, thetaHKD₂_eq_HKD₄, thetaHKD₄_eq_HKD₆, thetaHKD₆_eq_HKL₁_cut, thetaHKL₁_eq_HKN₄, thetaHKN₄_eq_HKL₇, thetaHKL₇_eq_HKL₁₃, thetaHKL₁₃_eq_HKF₁g, thetaHKF₁g_eq_HKF₁, thetaHKF₁_eq_HKL₁₉, thetaHKL₁₉_eq_HKF₂g, thetaHKF₂g_eq_HKF₂, thetaHKF₂_eq_HKL₂₀_cut, thetaHKL₂₀_eq_HKD₇, thetaHKD₇_eq_HKL₂₈, thetaHKL₂₈_eq_HKL₃₆, thetaHKL₃₆_eq_HKF₄g, thetaHKF₄g_eq_HKF₄, thetaHKF₄_eq_HKD₁₂, thetaHKD₁₂_eq_HKD₁₆, thetaHKD₁₆_eq_HKD₂₀, thetaHKD₂₀_eq_HKD₂₄, thetaHKD₂₄_eq_HKD₂₇, thetaHKD₂₇_eq_HKD₂₉, thetaHKD₂₉_eq_HKD₃₁, thetaHKD₃₁_eq_HKD₃₂, thetaHKD₃₂_eq_HKD₃₅, thetaHKD₃₅_eq_HKL₆₅, thetaHKL₆₅_eq_HKL₇₃, thetaHKL₇₃_eq_HKF₁₄g, thetaHKF₁₄g_eq_HKF₁₄, thetaHKF₁₄_eq_HKL₇₅, thetaHKL₇₅_eq_HKF₁₅g, thetaHKF₁₅g_eq_HKF₁₅, thetaHKF₁₅_eq_HKD₃₆, thetaHKD₃₆_eq_HKD₃₈, thetaHKD₃₈_eq_HKD₃₉, thetaHKD₃₉_eq_HKL₈₄, thetaHKL₈₄_eq_HKL₈₆, thetaHKL₈₆_eq_HKF₁₉g, thetaHKF₁₉g_eq_HKF₁₉, thetaHKF₁₉_eq_HKL₉₂, thetaHKL₉₂_eq_HKF₂₀g, thetaHKF₂₀g_eq_HKF₂₀, thetaHKF₂₀_eq_HKL₉₆, thetaHKL₉₆_eq_HKF₂₁g, thetaHKF₂₁g_eq_HKF₂₁, thetaHKF₂₁_eq_HKL₉₇_cut, thetaHKL₉₇_eq_HKD₄₀, thetaHKD₄₀_eq_HKD₄₁, thetaHKD₄₁_eq_HKD₄₂, thetaHKD₄₂_eq_HKD₄₃, thetaHKD₄₃_eq_HKD₄₄, thetaHKD₄₄_eq_HKD₄₅, thetaHKD₄₅_eq_HKD₄₆, thetaHKD₄₆_eq_HKD₄₇, thetaHKD₄₇_eq_HKD₄₉, thetaHKD₄₉_eq_HKD₅₀, thetaHKD₅₀_eq_HKD₅₁, thetaHKD₅₁_eq_HKD₅₃, thetaHKD₅₃_eq_HKD₅₄, thetaHKD₅₄_eq_HKD₅₅, thetaHKD₅₅_eq_HKD₅₆, thetaHKD₅₆_eq_HKD₅₇, thetaHKD₅₇_eq_HKD₅₈, thetaHKD₅₈_eq_HKD₅₉, thetaHKD₅₉_eq_HKL₁₆₃, thetaHKL₁₆₃_eq_HKL₁₆₇, thetaHKL₁₆₇_eq_HKF₄₀g, thetaHKF₄₀g_eq_HKF₄₀, thetaHKF₄₀_eq_HKF₄₁g, thetaHKF₄₁g_eq_HKF₄₁, thetaHKF₄₁_eq_HKL₁₆₈_cut, thetaHKL₁₆₈_eq_HKD₆₀, thetaHKD₆₀_eq_HKF₄₃g, thetaHKF₄₃g_eq_HKF₄₃, thetaHKF₄₃_eq_HKL₁₇₀, thetaHKL₁₇₀_eq_HKF₄₄g, thetaHKF₄₄g_eq_HKF₄₄, thetaHKF₄₄_eq_HKF₄₅g, thetaHKF₄₅g_eq_HKF₄₅, thetaHKF₄₅_eq_HKF₄₆g, thetaHKF₄₆g_eq_HKF₄₆, thetaHKF₄₆_eq_HKD₆₁, thetaHKD₆₁_eq_HKD₆₂, thetaHKD₆₂_eq_HKL₁₇₄, thetaHKL₁₇₄_eq_HKL₁₇₆, thetaHKL₁₇₆_eq_HKF₄₉g, thetaHKF₄₉g_eq_HKF₄₉, thetaHKF₄₉_eq_HKD₆₃, thetaHKD₆₃_eq_HKD₆₄, thetaHKD₆₄_eq_HKD₆₅, thetaHKD₆₅_eq_HKD₆₈, thetaHKD₆₈_eq_HKD₇₁, thetaHKD₇₁_eq_HKD₇₄, thetaHKD₇₄_eq_HKD₇₇, thetaHKD₇₇_eq_HKD₈₄, thetaHKD₈₄_eq_HKD₉₁, thetaHKD₉₁_eq_HKD₉₈, thetaHKD₉₈_eq_HKD₁₀₅, thetaHKD₁₀₅_eq_HKD₁₁₀, thetaHKD₁₁₀_eq_HKD₁₁₅, thetaHKD₁₁₅_eq_HKD₁₂₁, thetaHKD₁₂₁_eq_HKD₁₂₇, thetaHKD₁₂₇_eq_HKD₁₃₃, thetaHKD₁₃₃_eq_HKD₁₃₉, thetaHKD₁₃₉_eq_HKD₁₄₅, thetaHKD₁₄₅_eq_HKD₁₅₀, thetaHKD₁₅₀_eq_HKD₁₅₃, thetaHKD₁₅₃_eq_HKD₁₅₆, thetaHKD₁₅₆_eq_HKD₁₆₀, thetaHKD₁₆₀_eq_HKD₁₆₃, thetaHKD₁₆₃_eq_HKD₁₆₆, thetaHKD₁₆₆_eq_HKD₁₆₈, thetaHKD₁₆₈_eq_HKD₁₆₉, thetaHKD₁₆₉_eq_HKD₁₇₁, thetaHKD₁₇₁_eq_HKD₁₇₂, thetaHKD₁₇₂_eq_HKL₂₃₇, thetaHKL₂₃₇_eq_HKL₂₃₉, thetaHKL₂₃₉_eq_HKF₈₂g, thetaHKF₈₂g_eq_HKF₈₂, thetaHKF₈₂_eq_HKL₂₄₅, thetaHKL₂₄₅_eq_HKL₂₄₇, thetaHKL₂₄₇_eq_HKF₈₃g, thetaHKF₈₃g_eq_HKF₈₃, thetaHKF₈₃_eq_HKF₈₄g, thetaHKF₈₄g_eq_HKF₈₄, thetaHKF₈₄_eq_HKL₂₄₉, thetaHKL₂₄₉_eq_HKL₂₅₃, thetaHKL₂₅₃_eq_HKF₈₅g, thetaHKF₈₅g_eq_HKF₈₅, thetaHKF₈₅_eq_HKF₈₆g, thetaHKF₈₆g_eq_HKF₈₆, thetaHKF₈₆_eq_HKL₂₅₅, thetaHKL₂₅₅_eq_HKF₈₇g, thetaHKF₈₇g_eq_HKF₈₇, thetaHKF₈₇_eq_HKD₁₇₃, thetaHKD₁₇₃_eq_HKD₁₇₄, thetaHKD₁₇₄_eq_HKD₁₇₅, thetaHKD₁₇₅_eq_HKD₁₇₇, thetaHKD₁₇₇_eq_HKD₁₇₈, thetaHKD₁₇₈_eq_HKD₁₇₉, thetaHKD₁₇₉_eq_HKD₁₈₀, thetaHKD₁₈₀_eq_HKD₁₈₁, thetaHKD₁₈₁_eq_HKD₁₈₂, thetaHKD₁₈₂_eq_HeadE₁]

/-- `HeadG₂ ≪≫ Ω` in elementary cells. -/
theorem headG₂_omega_eq_E₁ (R R' S S' : B) :
    cyclicShiftThetaHeadG₂ R R' S S' ≪≫ cyclicShiftThetaOmega R R' S S' = cyclicShiftThetaHeadE₁ R R' S S' := by
  exact (headG₂_omega_eq R R' S S').trans (headK₀_eq_E₁ R R' S S')

/-- **The Θ-head in elementary cells behind r1, r2**: `D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. -/
theorem dressing₀_headΘ₁₀_omega_eq (R R' S S' : B) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftThetaOmega R R' S S' =
      cyclicShiftReduce₀Step1 R R' S S' ≪≫ cyclicShiftReduce₀Step2 R R' S S' ≪≫ cyclicShiftThetaHeadE₁ R R' S S' := by
  rw [← Iso.trans_assoc, dressing₀_headΘ₁₀_eq₂]
  simp only [Iso.trans_assoc]
  exact congrArg (fun x => cyclicShiftReduce₀Step1 R R' S S' ≪≫ cyclicShiftReduce₀Step2 R R' S S' ≪≫ x) (headG₂_omega_eq_E₁ R R' S S')

end BraidedMonoidalBicategory
end Cattrace
