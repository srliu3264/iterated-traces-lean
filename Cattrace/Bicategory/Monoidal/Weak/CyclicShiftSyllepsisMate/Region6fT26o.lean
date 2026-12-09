import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26n

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 15 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 4: slide (whiskerRightEquivUnit (assocUnit S' S R) R').symm after, then cancel; cancel (tensorRightIso₃₃ (hexR R S' S) R').symm with step 26 (right, 2 runs)
* the letter `a_{R,S',S⊗R'}` that `(hexR R S' (S ⊗ R'))⁻¹` makes is kept: a zigzag at `(pentagonator R S' S R')⁻¹`, its counit moved behind the three kills of the frame and slid to the first letter of the word
* reduction step 1: slide assocUnit R S' (S ⊗ R') after, then cancel; cancel (assocCounit R S' (S ⊗ R')).symm with step 2 (right, 1 runs)
* reduction step 1: cancel (hexR R S' (S ⊗ R')).symm with step 37 (right, 1 runs)
* reduction step 2: exchange blocks [27,36) and [36,37) (R) to enable a cancellation
* reduction step 3: slide (whiskerLeftEquivCounit S' (assocCounit R S R')).symm before, then cancel; cancel (tensorLeftIso₃₃ S' (hexR R S R')).symm with step 37 (right, 1 runs)

Continued in Region6fT26p.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₅₅_eq_HKF₈₇g (R R' S S' : B) : cyclicShiftThetaHKL₂₅₅ R R' S S' = cyclicShiftThetaHKF₈₇g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₅₅ cyclicShiftThetaHKF₈₇g cyclicShiftThetaHKPair₄₄x cyclicShiftThetaHKL₂₅₄ cyclicShiftThetaHKPairC₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 4. -/
def cyclicShiftThetaHKF₈₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₃₆ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₈₇g_eq_HKF₈₇ (R R' S S' : B) : cyclicShiftThetaHKF₈₇g R R' S S' = cyclicShiftThetaHKF₈₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₇g cyclicShiftThetaHKF₈₇
  rw [thetaHKPairC₂₈_eq]

/-- `(pentagonator R S' S R').symm` with a zigzag on its last source letter `assoc R S' (S ⊗ R')`: the unit `assocUnit R S' (S ⊗ R')` in front of it, the cell, the counit `assocCounit R S' (S ⊗ R')`. -/
def cyclicShiftThetaHKZ₁ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (whiskerRightIso (assocUnit R S' (S ⊗ R')) (assoc R S' (S ⊗ R'))) ≪⊗≫
    whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R')) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (assocCounit R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- The zigzag chain of `(pentagonator R S' S R').symm`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₈₈g (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (whiskerRightIso (assocUnit R S' (S ⊗ R')) (assoc R S' (S ⊗ R'))) ≪⊗≫
    whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R')) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (assocCounit R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKZ₁_eq_HKF₈₈g (R R' S S' : B) : cyclicShiftThetaHKZ₁ R R' S S' = cyclicShiftThetaHKF₈₈g R R' S S' := rfl

/-- The zigzag chain of `(pentagonator R S' S R').symm`, reduction step 1. -/
def cyclicShiftThetaHKF₈₈ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (λ_ (assoc R S' (S ⊗ R')) ≪≫ (ρ_ (assoc R S' (S ⊗ R'))).symm ≪≫ whiskerLeftIso (assoc R S' (S ⊗ R')) ((assocCounit R S' (S ⊗ R')).symm) ≪≫ (α_ (assoc R S' (S ⊗ R')) (assocInv R S' (S ⊗ R')) (assoc R S' (S ⊗ R'))).symm) ≪⊗≫
    whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R')) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (assocCounit R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₈₈g_eq_HKF₈₈ (R R' S S' : B) : cyclicShiftThetaHKF₈₈g R R' S S' = cyclicShiftThetaHKF₈₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₈g cyclicShiftThetaHKF₈₈
  rw [show whiskerRightIso (assocUnit R S' (S ⊗ R')) (assoc R S' (S ⊗ R')) = λ_ (assoc R S' (S ⊗ R')) ≪≫ (ρ_ (assoc R S' (S ⊗ R'))).symm ≪≫ whiskerLeftIso (assoc R S' (S ⊗ R')) ((assocCounit R S' (S ⊗ R')).symm) ≪≫ (α_ (assoc R S' (S ⊗ R')) (assocInv R S' (S ⊗ R')) (assoc R S' (S ⊗ R'))).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit R S' (S ⊗ R')) (assocCounit R S' (S ⊗ R')) (assocUnit_assocCounit_left R S' (S ⊗ R'))]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₅ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit R S' (S ⊗ R')).symm) ≪≫ whiskerRightIso ((pentagonator R S' S R').symm) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₅x (R R' S S' : B) := whiskerRightIso ((pentagonator R S' S R').symm) _ ≪≫ whiskerLeftIso _ ((assocCounit R S' (S ⊗ R')).symm)

theorem thetaHKPair₄₅_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₅ R R' S S' = cyclicShiftThetaHKPair₄₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The zigzag chain of `(pentagonator R S' S R').symm`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₈₉g (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₄₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (assocCounit R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₈₈_eq_HKF₈₉g (R R' S S' : B) : cyclicShiftThetaHKF₈₈ R R' S S' = cyclicShiftThetaHKF₈₉g R R' S S' := by
  unfold cyclicShiftThetaHKF₈₈ cyclicShiftThetaHKF₈₉g cyclicShiftThetaHKPair₄₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The zigzag chain of `(pentagonator R S' S R').symm`, reduction step 1. -/
def cyclicShiftThetaHKF₈₉ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₄₅x R R' S S' ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (assocCounit R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₈₉g_eq_HKF₈₉ (R R' S S' : B) : cyclicShiftThetaHKF₈₉g R R' S S' = cyclicShiftThetaHKF₈₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₉g cyclicShiftThetaHKF₈₉
  rw [thetaHKPair₄₅_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₂₉ (R R' S S' : B) := ((assocCounit R S' (S ⊗ R')).symm) ≪≫ (assocCounit R S' (S ⊗ R'))

theorem thetaHKPairC₂₉_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₂₉ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The zigzag chain of `(pentagonator R S' S R').symm`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₀g (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    (pentagonator R S' S R').symm ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (cyclicShiftThetaHKPairC₂₉ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₈₉_eq_HKF₉₀g (R R' S S' : B) : cyclicShiftThetaHKF₈₉ R R' S S' = cyclicShiftThetaHKF₉₀g R R' S S' := by
  unfold cyclicShiftThetaHKF₈₉ cyclicShiftThetaHKF₉₀g cyclicShiftThetaHKPair₄₅x cyclicShiftThetaHKPairC₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The zigzag chain of `(pentagonator R S' S R').symm`, reduction step 1. -/
def cyclicShiftThetaHKF₉₀ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    (pentagonator R S' S R').symm ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₀g_eq_HKF₉₀ (R R' S S' : B) : cyclicShiftThetaHKF₉₀g R R' S S' = cyclicShiftThetaHKF₉₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₀g cyclicShiftThetaHKF₉₀
  rw [thetaHKPairC₂₉_eq]

/-- The cell `(pentagonator R S' S R').symm` as a chain of one cell. -/
def cyclicShiftThetaHKZ₂ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    (pentagonator R S' S R').symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₀_eq_HKZ₂ (R R' S S' : B) : cyclicShiftThetaHKF₉₀ R R' S S' = cyclicShiftThetaHKZ₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₀ cyclicShiftThetaHKZ₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKZ₁_eq_HKZ₂ (R R' S S' : B) : cyclicShiftThetaHKZ₁ R R' S S' = cyclicShiftThetaHKZ₂ R R' S S' := by
  rw [thetaHKZ₁_eq_HKF₈₈g, thetaHKF₈₈g_eq_HKF₈₈, thetaHKF₈₈_eq_HKF₈₉g, thetaHKF₈₉g_eq_HKF₈₉, thetaHKF₈₉_eq_HKF₉₀g, thetaHKF₉₀g_eq_HKF₉₀, thetaHKF₉₀_eq_HKZ₂]

set_option linter.unusedSimpArgs false in
/-- `(pentagonator R S' S R').symm` is its zigzag chain `cyclicShiftThetaHKZ₁`. -/
theorem thetaHKZ₁_cell (R R' S S' : B) :
    (pentagonator R S' S R').symm = cyclicShiftThetaHKZ₁ R R' S S' := by
  rw [thetaHKZ₁_eq_HKZ₂]
  unfold cyclicShiftThetaHKZ₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₃₇ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R') ((tensorLeftIso₃₃ S' (hexR R S R')).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₃₈ (R R' S S' : B) :
    ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    whiskerRightIso (assocNat (braid R S') (𝟙 S) (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S') S R') (tensorIdRight (braid R S') S R')) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') ((hexR R S' (S ⊗ R')).symm) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₃₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₃₆` cut into segments. -/
def cyclicShiftThetaHKL₂₅₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator R S' S R').symm) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₃₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₃₆_eq_HKL₂₅₆ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₆ R R' S S' = cyclicShiftThetaHKL₂₅₆ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₃₆ cyclicShiftThetaHKL₂₅₆ cyclicShiftThetaHKSeg₁₃₇ cyclicShiftThetaHKSeg₁₃₈ cyclicShiftThetaHKSeg₁₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₃₆_eq_HKL₂₅₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₆ R R' S S' = cyclicShiftThetaHKL₂₅₆ R R' S S' := by
  rw [thetaHKSeg₁₃₆_eq_HKL₂₅₆]

/-- `(pentagonator R S' S R').symm` replaced by its zigzag chain. -/
def cyclicShiftThetaHKN₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKZ₁ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₃₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₂₅₆_eq_HKN₆ (R R' S S' : B) : cyclicShiftThetaHKL₂₅₆ R R' S S' = cyclicShiftThetaHKN₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₅₆ cyclicShiftThetaHKN₆
  rw [thetaHKZ₁_cell R R' S S']

theorem thetaHKSeg₁₃₆_eq_HKN₆_d (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₆ R R' S S' = cyclicShiftThetaHKN₆ R R' S S' := by
  rw [thetaHKSeg₁₃₆_eq_HKL₂₅₆_cut, thetaHKL₂₅₆_eq_HKN₆]

/-- `HKF₈₇` with `HKSeg₁₃₆` replaced by `HKN₆`. -/
def cyclicShiftThetaHKD₁₇₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKN₆ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₈₇_eq_HKD₁₇₃ (R R' S S' : B) : cyclicShiftThetaHKF₈₇ R R' S S' = cyclicShiftThetaHKD₁₇₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₇ cyclicShiftThetaHKD₁₇₃
  rw [thetaHKSeg₁₃₆_eq_HKN₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₀ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') (assocUnit R S' (S ⊗ R')) ≪⊗≫
    whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `HKZ₁` cut into segments. -/
def cyclicShiftThetaHKL₂₅₇ (R R' S S' : B) :
    assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≅
      (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R')) ≪⊗≫
    whiskerLeftIso ((assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) (assocCounit R S' (S ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKZ₁_eq_HKL₂₅₇ (R R' S S' : B) : cyclicShiftThetaHKZ₁ R R' S S' = cyclicShiftThetaHKL₂₅₇ R R' S S' := by
  unfold cyclicShiftThetaHKZ₁ cyclicShiftThetaHKL₂₅₇ cyclicShiftThetaHKSeg₁₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKZ₁_eq_HKL₂₅₇_cut (R R' S S' : B) : cyclicShiftThetaHKZ₁ R R' S S' = cyclicShiftThetaHKL₂₅₇ R R' S S' := by
  rw [thetaHKZ₁_eq_HKL₂₅₇]

/-- `HKN₆` with `HKZ₁` cut into segments. -/
def cyclicShiftThetaHKL₂₅₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₂₅₇ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₃₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKN₆_eq_HKL₂₅₈ (R R' S S' : B) : cyclicShiftThetaHKN₆ R R' S S' = cyclicShiftThetaHKL₂₅₈ R R' S S' := by
  unfold cyclicShiftThetaHKN₆ cyclicShiftThetaHKL₂₅₈
  rw [thetaHKZ₁_eq_HKL₂₅₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    hexR R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₅₂` cut into segments. -/
def cyclicShiftThetaHKL₂₅₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₅₂_eq_HKL₂₅₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₅₂ R R' S S' = cyclicShiftThetaHKL₂₅₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₅₂ cyclicShiftThetaHKL₂₅₉ cyclicShiftThetaHKSeg₁₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₅₂_eq_HKL₂₅₉_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₅₂ R R' S S' = cyclicShiftThetaHKL₂₅₉ R R' S S' := by
  rw [thetaHKSeg₅₂_eq_HKL₂₅₉]

/-- `HKSeg₁₃₉` with `HKSeg₅₂` cut into segments. -/
def cyclicShiftThetaHKL₂₆₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₂₅₉ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₃₉_eq_HKL₂₆₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₉ R R' S S' = cyclicShiftThetaHKL₂₆₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₃₉ cyclicShiftThetaHKL₂₆₀
  rw [thetaHKSeg₅₂_eq_HKL₂₅₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit S' S R') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₁ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₃₉` cut into segments. -/
def cyclicShiftThetaHKL₂₆₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₆₀_eq_HKL₂₆₁ (R R' S S' : B) : cyclicShiftThetaHKL₂₆₀ R R' S S' = cyclicShiftThetaHKL₂₆₁ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₆₀ cyclicShiftThetaHKL₂₆₁ cyclicShiftThetaHKL₂₅₉ cyclicShiftThetaHKSeg₁₄₂ cyclicShiftThetaHKSeg₁₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₃₉_eq_HKL₂₆₁_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₉ R R' S S' = cyclicShiftThetaHKL₂₆₁ R R' S S' := by
  rw [thetaHKSeg₁₃₉_eq_HKL₂₆₀, thetaHKL₂₆₀_eq_HKL₂₆₁]

/-- `HKN₆` with `HKSeg₁₃₉` cut into segments. -/
def cyclicShiftThetaHKL₂₆₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₂₅₇ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKL₂₆₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₂₅₈_eq_HKL₂₆₂ (R R' S S' : B) : cyclicShiftThetaHKL₂₅₈ R R' S S' = cyclicShiftThetaHKL₂₆₂ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₅₈ cyclicShiftThetaHKL₂₆₂
  rw [thetaHKSeg₁₃₉_eq_HKL₂₆₁_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₆ (R R' S S' : B) := whiskerLeftIso _ (assocCounit R S' (S ⊗ R')) ≪≫ whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') _ ≪≫ whiskerLeftIso _ (assocCounit R S' (S ⊗ R'))

theorem thetaHKPair₄₆_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₆ R R' S S' = cyclicShiftThetaHKPair₄₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The counit of the zigzag moved behind the three kills of the frame — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₁g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₄₆ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₆₂_eq_HKF₉₁g (R R' S S' : B) : cyclicShiftThetaHKL₂₆₂ R R' S S' = cyclicShiftThetaHKF₉₁g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₆₂ cyclicShiftThetaHKF₉₁g cyclicShiftThetaHKL₂₅₇ cyclicShiftThetaHKL₂₆₁ cyclicShiftThetaHKPair₄₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The counit of the zigzag moved behind the three kills of the frame. -/
def cyclicShiftThetaHKF₉₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₄₆x R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₁g_eq_HKF₉₁ (R R' S S' : B) : cyclicShiftThetaHKF₉₁g R R' S S' = cyclicShiftThetaHKF₉₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₁g cyclicShiftThetaHKF₉₁
  rw [thetaHKPair₄₆_eq]

theorem thetaHKN₆_eq_HKF₉₁_d (R R' S S' : B) : cyclicShiftThetaHKN₆ R R' S S' = cyclicShiftThetaHKF₉₁ R R' S S' := by
  rw [thetaHKN₆_eq_HKL₂₅₈, thetaHKL₂₅₈_eq_HKL₂₆₂, thetaHKL₂₆₂_eq_HKF₉₁g, thetaHKF₉₁g_eq_HKF₉₁]

/-- `HKD₁₇₃` with `HKN₆` replaced by `HKF₉₁`. -/
def cyclicShiftThetaHKD₁₇₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₁ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₃_eq_HKD₁₇₄ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₃ R R' S S' = cyclicShiftThetaHKD₁₇₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₃ cyclicShiftThetaHKD₁₇₄
  rw [thetaHKN₆_eq_HKF₉₁_d]

/-- The counit of the zigzag slid across the first letter `a_{R,S',S⊗R'}` of the word — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₂g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (α_ (assoc R S' (S ⊗ R')) (assocInv R S' (S ⊗ R')) (assoc R S' (S ⊗ R')) ≪≫ whiskerLeftIso (assoc R S' (S ⊗ R')) (assocCounit R S' (S ⊗ R')) ≪≫ ρ_ (assoc R S' (S ⊗ R')) ≪≫ (λ_ (assoc R S' (S ⊗ R'))).symm) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₁_eq_HKF₉₂g (R R' S S' : B) : cyclicShiftThetaHKF₉₁ R R' S S' = cyclicShiftThetaHKF₉₂g R R' S S' := by
  unfold cyclicShiftThetaHKF₉₁ cyclicShiftThetaHKF₉₂g cyclicShiftThetaHKPair₄₆x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The counit of the zigzag slid across the first letter `a_{R,S',S⊗R'}` of the word. -/
def cyclicShiftThetaHKF₉₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) (assoc R S' (S ⊗ R'))) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₂g_eq_HKF₉₂ (R R' S S' : B) : cyclicShiftThetaHKF₉₂g R R' S S' = cyclicShiftThetaHKF₉₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₂g cyclicShiftThetaHKF₉₂
  rw [show α_ (assoc R S' (S ⊗ R')) (assocInv R S' (S ⊗ R')) (assoc R S' (S ⊗ R')) ≪≫ whiskerLeftIso (assoc R S' (S ⊗ R')) (assocCounit R S' (S ⊗ R')) ≪≫ ρ_ (assoc R S' (S ⊗ R')) ≪≫ (λ_ (assoc R S' (S ⊗ R'))).symm = whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) (assoc R S' (S ⊗ R')) from (whiskerRightIso_unit_symm_eq_of_triangle (assocUnit R S' (S ⊗ R')) (assocCounit R S' (S ⊗ R')) (assocUnit_assocCounit_left R S' (S ⊗ R'))).symm]

theorem thetaHKF₉₁_eq_HKF₉₂_d (R R' S S' : B) : cyclicShiftThetaHKF₉₁ R R' S S' = cyclicShiftThetaHKF₉₂ R R' S S' := by
  rw [thetaHKF₉₁_eq_HKF₉₂g, thetaHKF₉₂g_eq_HKF₉₂]

/-- `HKD₁₇₄` with `HKF₉₁` replaced by `HKF₉₂`. -/
def cyclicShiftThetaHKD₁₇₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₂ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₄_eq_HKD₁₇₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₄ R R' S S' = cyclicShiftThetaHKD₁₇₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₄ cyclicShiftThetaHKD₁₇₅
  rw [thetaHKF₉₁_eq_HKF₉₂_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) (assoc R S' (S ⊗ R'))) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKF₉₂` cut into segments. -/
def cyclicShiftThetaHKL₂₆₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₄ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₂_eq_HKL₂₆₃ (R R' S S' : B) : cyclicShiftThetaHKF₉₂ R R' S S' = cyclicShiftThetaHKL₂₆₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₂ cyclicShiftThetaHKL₂₆₃ cyclicShiftThetaHKSeg₁₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₉₂_eq_HKL₂₆₃_cut (R R' S S' : B) : cyclicShiftThetaHKF₉₂ R R' S S' = cyclicShiftThetaHKL₂₆₃ R R' S S' := by
  rw [thetaHKF₉₂_eq_HKL₂₆₃]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₅ (R R' S S' : B) :
    ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≅
      assoc (R ⊗ S') S R' ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (pentagonator S' R S R') ≪⊗≫
    whiskerRightIso (assocNat (braid R S') (𝟙 S) (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S') S R') (tensorIdRight (braid R S') S R')) (assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₃₈` cut into segments. -/
def cyclicShiftThetaHKL₂₆₄ (R R' S S' : B) :
    ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc (R ⊗ S') S R' ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₅ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S') S R') ((hexR R S' (S ⊗ R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₃₈_eq_HKL₂₆₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₈ R R' S S' = cyclicShiftThetaHKL₂₆₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₃₈ cyclicShiftThetaHKL₂₆₄ cyclicShiftThetaHKSeg₁₄₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₃₈_eq_HKL₂₆₄_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₃₈ R R' S S' = cyclicShiftThetaHKL₂₆₄ R R' S S' := by
  rw [thetaHKSeg₁₃₈_eq_HKL₂₆₄]

/-- `HKSeg₁₄₄` with `HKSeg₁₃₈` cut into segments. -/
def cyclicShiftThetaHKL₂₆₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₂₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₂ R R' S S') (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) (assoc R S' (S ⊗ R'))) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₄₄_eq_HKL₂₆₅ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₄ R R' S S' = cyclicShiftThetaHKL₂₆₅ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₄₄ cyclicShiftThetaHKL₂₆₅
  rw [thetaHKSeg₁₃₈_eq_HKL₂₆₄_cut]

/-- `HKSeg₁₄₂` cut into segments. -/
def cyclicShiftThetaHKL₂₆₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (assocCounit R (S' ⊗ S) R') ((𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    whiskerLeftEquivCounit R (assocCounit S' S R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₄₂_eq_HKL₂₆₆ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₂ R R' S S' = cyclicShiftThetaHKL₂₆₆ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₄₂ cyclicShiftThetaHKL₂₆₆ cyclicShiftThetaHKSeg₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₄₂_eq_HKL₂₆₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₂ R R' S S' = cyclicShiftThetaHKL₂₆₆ R R' S S' := by
  rw [thetaHKSeg₁₄₂_eq_HKL₂₆₆]

/-- `HKSeg₁₄₄` with `HKSeg₁₄₂` cut into segments. -/
def cyclicShiftThetaHKL₂₆₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₂₆₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₀ R R' S S') (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKL₂₆₆ R R' S S') (assocInv R S' (S ⊗ R') ≫ assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) (assoc R S' (S ⊗ R'))) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKL₂₆₅_eq_HKL₂₆₇ (R R' S S' : B) : cyclicShiftThetaHKL₂₆₅ R R' S S' = cyclicShiftThetaHKL₂₆₇ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₆₅ cyclicShiftThetaHKL₂₆₇
  rw [thetaHKSeg₁₄₂_eq_HKL₂₆₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₄₇Y (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≅
      𝟙 ((R ⊗ S') ⊗ (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (assocUnit R S' (S ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator R S' S R').symm) (assocInv R S' (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (assocCounit R (S' ⊗ S) R') ((𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (assocInv R S' (S ⊗ R'))) ≪⊗≫
    (assocUnit R S' (S ⊗ R')).symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₇ (R R' S S' : B) := whiskerLeftIso _ ((hexR R S' (S ⊗ R')).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₄₇Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₇x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₄₇Y R R' S S') _ ≪≫ whiskerLeftIso _ ((hexR R S' (S ⊗ R')).symm)

theorem thetaHKPair₄₇_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₇ R R' S S' = cyclicShiftThetaHKPair₄₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₃g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₅ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    cyclicShiftThetaHKPair₄₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₆₇_eq_HKF₉₃g (R R' S S' : B) : cyclicShiftThetaHKL₂₆₇ R R' S S' = cyclicShiftThetaHKF₉₃g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₆₇ cyclicShiftThetaHKF₉₃g cyclicShiftThetaHKL₂₆₄ cyclicShiftThetaHKSeg₁₄₀ cyclicShiftThetaHKL₂₆₆ cyclicShiftThetaHKPair₄₇ cyclicShiftThetaHKPair₄₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 1. -/
def cyclicShiftThetaHKF₉₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₄₅ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    cyclicShiftThetaHKPair₄₇x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₃g_eq_HKF₉₃ (R R' S S' : B) : cyclicShiftThetaHKF₉₃g R R' S S' = cyclicShiftThetaHKF₉₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₃g cyclicShiftThetaHKF₉₃
  rw [thetaHKPair₄₇_eq]

theorem thetaHKSeg₁₄₄_eq_HKF₉₃_d (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₄ R R' S S' = cyclicShiftThetaHKF₉₃ R R' S S' := by
  rw [thetaHKSeg₁₄₄_eq_HKL₂₆₅, thetaHKL₂₆₅_eq_HKL₂₆₇, thetaHKL₂₆₇_eq_HKF₉₃g, thetaHKF₉₃g_eq_HKF₉₃]

/-- `HKL₂₆₃` with `HKSeg₁₄₄` replaced by `HKF₉₃`. -/
def cyclicShiftThetaHKD₁₇₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₃ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₂₆₃_eq_HKD₁₇₆ (R R' S S' : B) : cyclicShiftThetaHKL₂₆₃ R R' S S' = cyclicShiftThetaHKD₁₇₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₆₃ cyclicShiftThetaHKD₁₇₆
  rw [thetaHKSeg₁₄₄_eq_HKF₉₃_d]

theorem thetaHKF₉₂_eq_HKD₁₇₆_d (R R' S S' : B) : cyclicShiftThetaHKF₉₂ R R' S S' = cyclicShiftThetaHKD₁₇₆ R R' S S' := by
  rw [thetaHKF₉₂_eq_HKL₂₆₃_cut, thetaHKL₂₆₃_eq_HKD₁₇₆]

/-- `HKD₁₇₅` with `HKF₉₂` replaced by `HKD₁₇₆`. -/
def cyclicShiftThetaHKD₁₇₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₇₆ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₅_eq_HKD₁₇₇ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₅ R R' S S' = cyclicShiftThetaHKD₁₇₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₅ cyclicShiftThetaHKD₁₇₇
  rw [thetaHKF₉₂_eq_HKD₁₇₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₄₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₇Y R R' S S') ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `HKF₉₃` cut into segments. -/
def cyclicShiftThetaHKL₂₆₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R'))) ≪⊗≫
    (hexR R S' (S ⊗ R')).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₃_eq_HKL₂₆₈ (R R' S S' : B) : cyclicShiftThetaHKF₉₃ R R' S S' = cyclicShiftThetaHKL₂₆₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₃ cyclicShiftThetaHKL₂₆₈ cyclicShiftThetaHKPair₄₇x cyclicShiftThetaHKSeg₁₄₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₉₃_eq_HKL₂₆₈_cut (R R' S S' : B) : cyclicShiftThetaHKF₉₃ R R' S S' = cyclicShiftThetaHKL₂₆₈ R R' S S' := by
  rw [thetaHKF₉₃_eq_HKL₂₆₈]

/-- `HKD₁₇₆` with `HKF₉₃` cut into segments. -/
def cyclicShiftThetaHKL₂₆₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₂₆₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₁₄₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₆_eq_HKL₂₆₉ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₆ R R' S S' = cyclicShiftThetaHKL₂₆₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₆ cyclicShiftThetaHKL₂₆₉
  rw [thetaHKF₉₃_eq_HKL₂₆₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₄₇ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₄₃` cut into segments. -/
def cyclicShiftThetaHKL₂₇₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (cyclicShiftThetaHKSeg₁₄₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₄₃_eq_HKL₂₇₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₃ R R' S S' = cyclicShiftThetaHKL₂₇₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₄₃ cyclicShiftThetaHKL₂₇₀ cyclicShiftThetaHKSeg₁₄₁ cyclicShiftThetaHKSeg₁₄₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₄₃_eq_HKL₂₇₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₄₃ R R' S S' = cyclicShiftThetaHKL₂₇₀ R R' S S' := by
  rw [thetaHKSeg₁₄₃_eq_HKL₂₇₀]

/-- `HKD₁₇₆` with `HKSeg₁₄₃` cut into segments. -/
def cyclicShiftThetaHKL₂₇₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₂₆₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    cyclicShiftThetaHKL₂₇₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₂₆₉_eq_HKL₂₇₁ (R R' S S' : B) : cyclicShiftThetaHKL₂₆₉ R R' S S' = cyclicShiftThetaHKL₂₇₁ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₆₉ cyclicShiftThetaHKL₂₇₁
  rw [thetaHKSeg₁₄₃_eq_HKL₂₇₀_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₃₀ (R R' S S' : B) := ((hexR R S' (S ⊗ R')).symm) ≪≫ (hexR R S' (S ⊗ R'))

theorem thetaHKPairC₃₀_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₃₀ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₄g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPairC₃₀ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (cyclicShiftThetaHKSeg₁₄₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₇₁_eq_HKF₉₄g (R R' S S' : B) : cyclicShiftThetaHKL₂₇₁ R R' S S' = cyclicShiftThetaHKF₉₄g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₇₁ cyclicShiftThetaHKF₉₄g cyclicShiftThetaHKL₂₆₈ cyclicShiftThetaHKL₂₇₀ cyclicShiftThetaHKPairC₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 1. -/
def cyclicShiftThetaHKF₉₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerRightIso (Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (cyclicShiftThetaHKSeg₁₄₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₄g_eq_HKF₉₄ (R R' S S' : B) : cyclicShiftThetaHKF₉₄g R R' S S' = cyclicShiftThetaHKF₉₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₄g cyclicShiftThetaHKF₉₄
  rw [thetaHKPairC₃₀_eq]

theorem thetaHKD₁₇₆_eq_HKF₉₄_d (R R' S S' : B) : cyclicShiftThetaHKD₁₇₆ R R' S S' = cyclicShiftThetaHKF₉₄ R R' S S' := by
  rw [thetaHKD₁₇₆_eq_HKL₂₆₉, thetaHKL₂₆₉_eq_HKL₂₇₁, thetaHKL₂₇₁_eq_HKF₉₄g, thetaHKF₉₄g_eq_HKF₉₄]

/-- `HKD₁₇₇` with `HKD₁₇₆` replaced by `HKF₉₄`. -/
def cyclicShiftThetaHKD₁₇₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₄ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₇_eq_HKD₁₇₈ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₇ R R' S S' = cyclicShiftThetaHKD₁₇₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₇ cyclicShiftThetaHKD₁₇₈
  rw [thetaHKD₁₇₆_eq_HKF₉₄_d]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₈ (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm)

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₈x (R R' S S' : B) := whiskerLeftIso _ ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') _

theorem thetaHKPair₄₈_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₈ R R' S S' = cyclicShiftThetaHKPair₄₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₅g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₈ R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₉₄_eq_HKF₉₅g (R R' S S' : B) : cyclicShiftThetaHKF₉₄ R R' S S' = cyclicShiftThetaHKF₉₅g R R' S S' := by
  unfold cyclicShiftThetaHKF₉₄ cyclicShiftThetaHKF₉₅g cyclicShiftThetaHKSeg₁₄₇ cyclicShiftThetaHKPair₄₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 2. -/
def cyclicShiftThetaHKF₉₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₈x R R' S S') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₉₅g_eq_HKF₉₅ (R R' S S' : B) : cyclicShiftThetaHKF₉₅g R R' S S' = cyclicShiftThetaHKF₉₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₉₅g cyclicShiftThetaHKF₉₅
  rw [thetaHKPair₄₈_eq]

theorem thetaHKF₉₄_eq_HKF₉₅_d (R R' S S' : B) : cyclicShiftThetaHKF₉₄ R R' S S' = cyclicShiftThetaHKF₉₅ R R' S S' := by
  rw [thetaHKF₉₄_eq_HKF₉₅g, thetaHKF₉₅g_eq_HKF₉₅]

/-- `HKD₁₇₈` with `HKF₉₄` replaced by `HKF₉₅`. -/
def cyclicShiftThetaHKD₁₇₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₃₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R'))) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₉₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₈_eq_HKD₁₇₉ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₈ R R' S S' = cyclicShiftThetaHKD₁₇₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₈ cyclicShiftThetaHKD₁₇₉
  rw [thetaHKF₉₄_eq_HKF₉₅_d]

/-- After the zigzag on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₉₆g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (λ_ ((𝟙 S' ⊗ₘ assoc R S R')) ≪≫ (ρ_ ((𝟙 S' ⊗ₘ assoc R S R'))).symm ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R S R')) ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ≪≫ (α_ ((𝟙 S' ⊗ₘ assoc R S R')) ((𝟙 S' ⊗ₘ assocInv R S R')) ((𝟙 S' ⊗ₘ assoc R S R'))).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₄₆ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
