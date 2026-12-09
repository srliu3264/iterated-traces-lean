import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26l

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 13 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* SL-mid at `(R, syllepsis S' S, R')` read backwards: the two naturalities of `a_{R,·,R'}` and the head's kill of `ν_{S',S}` in the slot `R ⊗ (− ⊗ R')` are the kill in the slot `(R ⊗ −) ⊗ R'`
* reduction step 1: cancel whiskerRightEquivCounit (assocCounit R S' S) R' with step 24 (right, 3 runs)
* reduction step 2: slide (assocUnit (S' ⊗ S) R' R).symm after, then cancel; cancel (hexR R (S' ⊗ S) R').symm with step 24 (right, 2 runs)

Continued in Region6fT26n.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem thetaHKD₁₄₇_eq_HKL₂₂₃ (R R' S S' : B) : cyclicShiftThetaHKD₁₄₇ R R' S S' = cyclicShiftThetaHKL₂₂₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₄₇ cyclicShiftThetaHKL₂₂₃
  rw [thetaHKD₁₄₆_eq_HKL₂₂₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₃₆Y (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≅
      assoc R (S' ⊗ S) R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₆ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm)) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₃₆Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₃₆Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm))

theorem thetaHKPair₃₆_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₆ R R' S S' = cyclicShiftThetaHKPair₃₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The kill between the two naturalities moved behind the kill of `ν_{S',S}` — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇₄g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₂₂ R R' S S') ≪⊗≫
    cyclicShiftThetaHKPair₃₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₂₃_eq_HKF₇₄g (R R' S S' : B) : cyclicShiftThetaHKL₂₂₃ R R' S S' = cyclicShiftThetaHKF₇₄g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₂₃ cyclicShiftThetaHKF₇₄g cyclicShiftThetaHKL₂₂₂ cyclicShiftThetaHKPair₃₆ cyclicShiftThetaHKPair₃₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The kill between the two naturalities moved behind the kill of `ν_{S',S}`. -/
def cyclicShiftThetaHKF₇₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₂₂ R R' S S') ≪⊗≫
    cyclicShiftThetaHKPair₃₆x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₄g_eq_HKF₇₄ (R R' S S' : B) : cyclicShiftThetaHKF₇₄g R R' S S' = cyclicShiftThetaHKF₇₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₄g cyclicShiftThetaHKF₇₄
  rw [thetaHKPair₃₆_eq]

theorem thetaHKD₁₄₇_eq_HKF₇₄_d (R R' S S' : B) : cyclicShiftThetaHKD₁₄₇ R R' S S' = cyclicShiftThetaHKF₇₄ R R' S S' := by
  rw [thetaHKD₁₄₇_eq_HKL₂₂₃, thetaHKL₂₂₃_eq_HKF₇₄g, thetaHKF₇₄g_eq_HKF₇₄]

/-- `HKD₁₄₈` with `HKD₁₄₇` replaced by `HKF₇₄`. -/
def cyclicShiftThetaHKD₁₅₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₇₄ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₄₈_eq_HKD₁₅₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₄₈ R R' S S' = cyclicShiftThetaHKD₁₅₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₄₈ cyclicShiftThetaHKD₁₅₁
  rw [thetaHKD₁₄₇_eq_HKF₇₄_d]

/-- `HKD₁₄₉` with `HKD₁₄₈` replaced by `HKD₁₅₁`. -/
def cyclicShiftThetaHKD₁₅₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₅₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₄₉_eq_HKD₁₅₂ (R R' S S' : B) : cyclicShiftThetaHKD₁₄₉ R R' S S' = cyclicShiftThetaHKD₁₅₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₄₉ cyclicShiftThetaHKD₁₅₂
  rw [thetaHKD₁₄₈_eq_HKD₁₅₁]

/-- `HKD₁₅₀` with `HKD₁₄₉` replaced by `HKD₁₅₂`. -/
def cyclicShiftThetaHKD₁₅₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₅₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₀_eq_HKD₁₅₃ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₀ R R' S S' = cyclicShiftThetaHKD₁₅₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₀ cyclicShiftThetaHKD₁₅₃
  rw [thetaHKD₁₄₉_eq_HKD₁₅₂]

/-- SL-mid at `(R, syllepsis S' S, R')`: the kill in the slot `(R ⊗ −) ⊗ R'` against the kill in the slot `R ⊗ (− ⊗ R')` and the two middle-slot naturalities of `a` — the cells of the step gathered. -/
def cyclicShiftThetaHKB₁g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₁₈ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 R) (braid S S') (𝟙 R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₇₄_eq_HKB₁g (R R' S S' : B) : cyclicShiftThetaHKF₇₄ R R' S S' = cyclicShiftThetaHKB₁g R R' S S' := by
  unfold cyclicShiftThetaHKF₇₄ cyclicShiftThetaHKB₁g cyclicShiftThetaHKSeg₁₂₂ cyclicShiftThetaHKSeg₁₂₁ cyclicShiftThetaHKSeg₁₂₀ cyclicShiftThetaHKPair₃₆x cyclicShiftThetaHKPair₃₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- SL-mid at `(R, syllepsis S' S, R')`: the kill in the slot `(R ⊗ −) ⊗ R'` against the kill in the slot `R ⊗ (− ⊗ R')` and the two middle-slot naturalities of `a`. -/
def cyclicShiftThetaHKB₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₁₈ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') (assoc R (S' ⊗ S) R') ≪≫ λ_ (assoc R (S' ⊗ S) R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKB₁g_eq_HKB₁ (R R' S S' : B) : cyclicShiftThetaHKB₁g R R' S S' = cyclicShiftThetaHKB₁ R R' S S' := by
  unfold cyclicShiftThetaHKB₁g cyclicShiftThetaHKB₁
  rw [whiskerEquivCounit_mid_eq R (syllepsis S' S) R']
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₇₄_eq_HKB₁_d (R R' S S' : B) : cyclicShiftThetaHKF₇₄ R R' S S' = cyclicShiftThetaHKB₁ R R' S S' := by
  rw [thetaHKF₇₄_eq_HKB₁g, thetaHKB₁g_eq_HKB₁]

/-- `HKD₁₅₁` with `HKF₇₄` replaced by `HKB₁`. -/
def cyclicShiftThetaHKD₁₅₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKB₁ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₁_eq_HKD₁₅₄ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₁ R R' S S' = cyclicShiftThetaHKD₁₅₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₁ cyclicShiftThetaHKD₁₅₄
  rw [thetaHKF₇₄_eq_HKB₁_d]

/-- `HKD₁₅₂` with `HKD₁₅₁` replaced by `HKD₁₅₄`. -/
def cyclicShiftThetaHKD₁₅₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₅₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₂_eq_HKD₁₅₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₂ R R' S S' = cyclicShiftThetaHKD₁₅₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₂ cyclicShiftThetaHKD₁₅₅
  rw [thetaHKD₁₅₁_eq_HKD₁₅₄]

/-- `HKD₁₅₃` with `HKD₁₅₂` replaced by `HKD₁₅₅`. -/
def cyclicShiftThetaHKD₁₅₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₅₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₃_eq_HKD₁₅₆ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₃ R R' S S' = cyclicShiftThetaHKD₁₅₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₃ cyclicShiftThetaHKD₁₅₆
  rw [thetaHKD₁₅₂_eq_HKD₁₅₅]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₃₇Y (R R' S S' : B) :
    (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ (assoc S' S R ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R (S' ⊗ S) ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R) R').symm) (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    (hexR R (S' ⊗ S) R').symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₇ (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₃₇Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₇x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₃₇Y R R' S S') ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') _

theorem thetaHKPair₃₇_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₇ R R' S S' = cyclicShiftThetaHKPair₃₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇₅g (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S S') R') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightIso₃₃ (hexR R S' S) R').symm) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₃₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₁₈_eq_HKF₇₅g (R R' S S' : B) : cyclicShiftThetaHKSeg₁₁₈ R R' S S' = cyclicShiftThetaHKF₇₅g R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₁₈ cyclicShiftThetaHKF₇₅g hexRVar₁TensorRight cyclicShiftThetaHKPair₃₇ cyclicShiftThetaHKPair₃₇Y varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1. -/
def cyclicShiftThetaHKF₇₅ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S S') R') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightIso₃₃ (hexR R S' S) R').symm) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₃₇x R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₅g_eq_HKF₇₅ (R R' S S' : B) : cyclicShiftThetaHKF₇₅g R R' S S' = cyclicShiftThetaHKF₇₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₅g cyclicShiftThetaHKF₇₅
  rw [thetaHKPair₃₇_eq]

theorem thetaHKSeg₁₁₈_eq_HKF₇₅_d (R R' S S' : B) : cyclicShiftThetaHKSeg₁₁₈ R R' S S' = cyclicShiftThetaHKF₇₅ R R' S S' := by
  rw [thetaHKSeg₁₁₈_eq_HKF₇₅g, thetaHKF₇₅g_eq_HKF₇₅]

/-- `HKB₁` with `HKSeg₁₁₈` replaced by `HKF₇₅`. -/
def cyclicShiftThetaHKD₁₅₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKF₇₅ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') (assoc R (S' ⊗ S) R') ≪≫ λ_ (assoc R (S' ⊗ S) R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHKB₁_eq_HKD₁₅₇ (R R' S S' : B) : cyclicShiftThetaHKB₁ R R' S S' = cyclicShiftThetaHKD₁₅₇ R R' S S' := by
  unfold cyclicShiftThetaHKB₁ cyclicShiftThetaHKD₁₅₇
  rw [thetaHKSeg₁₁₈_eq_HKF₇₅_d]

/-- `HKD₁₅₄` with `HKB₁` replaced by `HKD₁₅₇`. -/
def cyclicShiftThetaHKD₁₅₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₅₇ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₄_eq_HKD₁₅₈ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₄ R R' S S' = cyclicShiftThetaHKD₁₅₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₄ cyclicShiftThetaHKD₁₅₈
  rw [thetaHKB₁_eq_HKD₁₅₇]

/-- `HKD₁₅₅` with `HKD₁₅₄` replaced by `HKD₁₅₈`. -/
def cyclicShiftThetaHKD₁₅₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₅₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₅_eq_HKD₁₅₉ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₅ R R' S S' = cyclicShiftThetaHKD₁₅₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₅ cyclicShiftThetaHKD₁₅₉
  rw [thetaHKD₁₅₄_eq_HKD₁₅₈]

/-- `HKD₁₅₆` with `HKD₁₅₅` replaced by `HKD₁₅₉`. -/
def cyclicShiftThetaHKD₁₆₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₅₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₆_eq_HKD₁₆₀ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₆ R R' S S' = cyclicShiftThetaHKD₁₆₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₆ cyclicShiftThetaHKD₁₆₀
  rw [thetaHKD₁₅₅_eq_HKD₁₅₉]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₂₃ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S S') R') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightIso₃₃ (hexR R S' S) R').symm) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₃₇Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKF₇₅` cut into segments. -/
def cyclicShiftThetaHKL₂₂₄ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₃ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₇₅_eq_HKL₂₂₄ (R R' S S' : B) : cyclicShiftThetaHKF₇₅ R R' S S' = cyclicShiftThetaHKL₂₂₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₅ cyclicShiftThetaHKL₂₂₄ cyclicShiftThetaHKPair₃₇x cyclicShiftThetaHKSeg₁₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₇₅_eq_HKL₂₂₄_cut (R R' S S' : B) : cyclicShiftThetaHKF₇₅ R R' S S' = cyclicShiftThetaHKL₂₂₄ R R' S S' := by
  rw [thetaHKF₇₅_eq_HKL₂₂₄]

/-- `HKD₁₅₇` with `HKF₇₅` cut into segments. -/
def cyclicShiftThetaHKL₂₂₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₂₂₄ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') (assoc R (S' ⊗ S) R') ≪≫ λ_ (assoc R (S' ⊗ S) R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₇_eq_HKL₂₂₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₇ R R' S S' = cyclicShiftThetaHKL₂₂₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₇ cyclicShiftThetaHKL₂₂₅
  rw [thetaHKF₇₅_eq_HKL₂₂₄_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₈ (R R' S S' : B) := whiskerLeftIso _ (whiskerRightEquivCounit (assocCounit R S' S) R') ≪≫ whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₈x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') _ ≪≫ whiskerLeftIso _ (whiskerRightEquivCounit (assocCounit R S' S) R')

theorem thetaHKPair₃₈_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₈ R R' S S' = cyclicShiftThetaHKPair₃₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇₆g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₃₈ R R' S S') (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₂₅_eq_HKF₇₆g (R R' S S' : B) : cyclicShiftThetaHKL₂₂₅ R R' S S' = cyclicShiftThetaHKF₇₆g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₂₅ cyclicShiftThetaHKF₇₆g cyclicShiftThetaHKL₂₂₄ cyclicShiftThetaHKPair₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1. -/
def cyclicShiftThetaHKF₇₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₃₈x R R' S S') (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₆g_eq_HKF₇₆ (R R' S S' : B) : cyclicShiftThetaHKF₇₆g R R' S S' = cyclicShiftThetaHKF₇₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₆g cyclicShiftThetaHKF₇₆
  rw [thetaHKPair₃₈_eq]

theorem thetaHKD₁₅₇_eq_HKF₇₆_d (R R' S S' : B) : cyclicShiftThetaHKD₁₅₇ R R' S S' = cyclicShiftThetaHKF₇₆ R R' S S' := by
  rw [thetaHKD₁₅₇_eq_HKL₂₂₅, thetaHKL₂₂₅_eq_HKF₇₆g, thetaHKF₇₆g_eq_HKF₇₆]

/-- `HKD₁₅₈` with `HKD₁₅₇` replaced by `HKF₇₆`. -/
def cyclicShiftThetaHKD₁₆₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₇₆ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₈_eq_HKD₁₆₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₈ R R' S S' = cyclicShiftThetaHKD₁₆₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₈ cyclicShiftThetaHKD₁₆₁
  rw [thetaHKD₁₅₇_eq_HKF₇₆_d]

/-- `HKD₁₅₉` with `HKD₁₅₈` replaced by `HKD₁₆₁`. -/
def cyclicShiftThetaHKD₁₆₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₆₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₅₉_eq_HKD₁₆₂ (R R' S S' : B) : cyclicShiftThetaHKD₁₅₉ R R' S S' = cyclicShiftThetaHKD₁₆₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₅₉ cyclicShiftThetaHKD₁₆₂
  rw [thetaHKD₁₅₈_eq_HKD₁₆₁]

/-- `HKD₁₆₀` with `HKD₁₅₉` replaced by `HKD₁₆₂`. -/
def cyclicShiftThetaHKD₁₆₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₆₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₀_eq_HKD₁₆₃ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₀ R R' S S' = cyclicShiftThetaHKD₁₆₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₀ cyclicShiftThetaHKD₁₆₃
  rw [thetaHKD₁₅₉_eq_HKD₁₆₂]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₉ (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm))

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₉x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm)) ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') _

theorem thetaHKPair₃₉_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₉ R R' S S' = cyclicShiftThetaHKPair₃₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇₇g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKPair₃₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₇₆_eq_HKF₇₇g (R R' S S' : B) : cyclicShiftThetaHKF₇₆ R R' S S' = cyclicShiftThetaHKF₇₇g R R' S S' := by
  unfold cyclicShiftThetaHKF₇₆ cyclicShiftThetaHKF₇₇g cyclicShiftThetaHKPair₃₈x cyclicShiftThetaHKPair₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1. -/
def cyclicShiftThetaHKF₇₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKPair₃₉x R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₇g_eq_HKF₇₇ (R R' S S' : B) : cyclicShiftThetaHKF₇₇g R R' S S' = cyclicShiftThetaHKF₇₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₇g cyclicShiftThetaHKF₇₇
  rw [thetaHKPair₃₉_eq]

theorem thetaHKF₇₆_eq_HKF₇₇_d (R R' S S' : B) : cyclicShiftThetaHKF₇₆ R R' S S' = cyclicShiftThetaHKF₇₇ R R' S S' := by
  rw [thetaHKF₇₆_eq_HKF₇₇g, thetaHKF₇₇g_eq_HKF₇₇]

/-- `HKD₁₆₁` with `HKF₇₆` replaced by `HKF₇₇`. -/
def cyclicShiftThetaHKD₁₆₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₇₇ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₁_eq_HKD₁₆₄ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₁ R R' S S' = cyclicShiftThetaHKD₁₆₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₁ cyclicShiftThetaHKD₁₆₄
  rw [thetaHKF₇₆_eq_HKF₇₇_d]

/-- `HKD₁₆₂` with `HKD₁₆₁` replaced by `HKD₁₆₄`. -/
def cyclicShiftThetaHKD₁₆₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₆₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₂_eq_HKD₁₆₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₂ R R' S S' = cyclicShiftThetaHKD₁₆₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₂ cyclicShiftThetaHKD₁₆₅
  rw [thetaHKD₁₆₁_eq_HKD₁₆₄]

/-- `HKD₁₆₃` with `HKD₁₆₂` replaced by `HKD₁₆₅`. -/
def cyclicShiftThetaHKD₁₆₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₆₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₃_eq_HKD₁₆₆ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₃ R R' S S' = cyclicShiftThetaHKD₁₆₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₃ cyclicShiftThetaHKD₁₆₆
  rw [thetaHKD₁₆₂_eq_HKD₁₆₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₂₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

/-- `HKF₇₇` cut into segments. -/
def cyclicShiftThetaHKL₂₂₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₄ R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' S) R') (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₇₇_eq_HKL₂₂₆ (R R' S S' : B) : cyclicShiftThetaHKF₇₇ R R' S S' = cyclicShiftThetaHKL₂₂₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₇ cyclicShiftThetaHKL₂₂₆ cyclicShiftThetaHKPair₃₉x cyclicShiftThetaHKSeg₁₂₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₇₇_eq_HKL₂₂₆_cut (R R' S S' : B) : cyclicShiftThetaHKF₇₇ R R' S S' = cyclicShiftThetaHKL₂₂₆ R R' S S' := by
  rw [thetaHKF₇₇_eq_HKL₂₂₆]

/-- `HKD₁₆₄` with `HKF₇₇` cut into segments. -/
def cyclicShiftThetaHKL₂₂₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₂₂₆ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₄_eq_HKL₂₂₇ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₄ R R' S S' = cyclicShiftThetaHKL₂₂₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₄ cyclicShiftThetaHKL₂₂₇
  rw [thetaHKF₇₇_eq_HKL₂₂₆_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₂₆ (R R' S S' : B) := (whiskerRightEquivCounit (assocCounit R S' S) R') ≪≫ ((whiskerRightEquivCounit (assocCounit R S' S) R').symm)

theorem thetaHKPairC₂₆_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₂₆ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇₈g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₄ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPairC₂₆ R R' S S') (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₂₇_eq_HKF₇₈g (R R' S S' : B) : cyclicShiftThetaHKL₂₂₇ R R' S S' = cyclicShiftThetaHKF₇₈g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₂₇ cyclicShiftThetaHKF₇₈g cyclicShiftThetaHKL₂₂₆ cyclicShiftThetaHKPairC₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 1. -/
def cyclicShiftThetaHKF₇₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₄ R R' S S' ≪⊗≫
    whiskerRightIso (Iso.refl ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R'))) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₈g_eq_HKF₇₈ (R R' S S' : B) : cyclicShiftThetaHKF₇₈g R R' S S' = cyclicShiftThetaHKF₇₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₈g cyclicShiftThetaHKF₇₈
  rw [thetaHKPairC₂₆_eq]

theorem thetaHKD₁₆₄_eq_HKF₇₈_d (R R' S S' : B) : cyclicShiftThetaHKD₁₆₄ R R' S S' = cyclicShiftThetaHKF₇₈ R R' S S' := by
  rw [thetaHKD₁₆₄_eq_HKL₂₂₇, thetaHKL₂₂₇_eq_HKF₇₈g, thetaHKF₇₈g_eq_HKF₇₈]

/-- `HKD₁₆₅` with `HKD₁₆₄` replaced by `HKF₇₈`. -/
def cyclicShiftThetaHKD₁₆₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₇₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₅_eq_HKD₁₆₇ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₅ R R' S S' = cyclicShiftThetaHKD₁₆₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₅ cyclicShiftThetaHKD₁₆₇
  rw [thetaHKD₁₆₄_eq_HKF₇₈_d]

/-- `HKD₁₆₆` with `HKD₁₆₅` replaced by `HKD₁₆₇`. -/
def cyclicShiftThetaHKD₁₆₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₆₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₆_eq_HKD₁₆₈ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₆ R R' S S' = cyclicShiftThetaHKD₁₆₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₆ cyclicShiftThetaHKD₁₆₈
  rw [thetaHKD₁₆₅_eq_HKD₁₆₇]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₂₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₄` cut into segments. -/
def cyclicShiftThetaHKL₂₂₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₂₄_eq_HKL₂₂₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₂₄ R R' S S' = cyclicShiftThetaHKL₂₂₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₂₄ cyclicShiftThetaHKL₂₂₈ cyclicShiftThetaHKSeg₁₂₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₂₄_eq_HKL₂₂₈_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₂₄ R R' S S' = cyclicShiftThetaHKL₂₂₈ R R' S S' := by
  rw [thetaHKSeg₁₂₄_eq_HKL₂₂₈]

/-- `HKF₇₈` with `HKSeg₁₂₄` cut into segments. -/
def cyclicShiftThetaHKL₂₂₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₂₂₈ R R' S S' ≪⊗≫
    whiskerRightIso (Iso.refl ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R'))) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₈_eq_HKL₂₂₉ (R R' S S' : B) : cyclicShiftThetaHKF₇₈ R R' S S' = cyclicShiftThetaHKL₂₂₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₈ cyclicShiftThetaHKL₂₂₉
  rw [thetaHKSeg₁₂₄_eq_HKL₂₂₈_cut]

/-- `HKF₇₈` cut into segments. -/
def cyclicShiftThetaHKL₂₃₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₂₉_eq_HKL₂₃₀ (R R' S S' : B) : cyclicShiftThetaHKL₂₂₉ R R' S S' = cyclicShiftThetaHKL₂₃₀ R R' S S' := by
  unfold cyclicShiftThetaHKL₂₂₉ cyclicShiftThetaHKL₂₃₀ cyclicShiftThetaHKL₂₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₇₈_eq_HKL₂₃₀_cut (R R' S S' : B) : cyclicShiftThetaHKF₇₈ R R' S S' = cyclicShiftThetaHKL₂₃₀ R R' S S' := by
  rw [thetaHKF₇₈_eq_HKL₂₂₉, thetaHKL₂₂₉_eq_HKL₂₃₀]

/-- `HKD₁₆₇` with `HKF₇₈` cut into segments. -/
def cyclicShiftThetaHKL₂₃₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₂₃₀ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₇_eq_HKL₂₃₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₇ R R' S S' = cyclicShiftThetaHKL₂₃₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₇ cyclicShiftThetaHKL₂₃₁
  rw [thetaHKF₇₈_eq_HKL₂₃₀_cut]

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₇₉g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₂₅ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((assocUnit (S' ⊗ S) R' R).symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₃₁_eq_HKF₇₉g (R R' S S' : B) : cyclicShiftThetaHKL₂₃₁ R R' S S' = cyclicShiftThetaHKF₇₉g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₃₁ cyclicShiftThetaHKF₇₉g cyclicShiftThetaHKL₂₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 2. -/
def cyclicShiftThetaHKF₇₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₂₅ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) ≪≫ ρ_ (assoc (S' ⊗ S) R' R) ≪≫ (λ_ (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₉g_eq_HKF₇₉ (R R' S S' : B) : cyclicShiftThetaHKF₇₉g R R' S S' = cyclicShiftThetaHKF₇₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₉g cyclicShiftThetaHKF₇₉
  rw [show whiskerRightIso ((assocUnit (S' ⊗ S) R' R).symm) (assoc (S' ⊗ S) R' R) = α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) ≪≫ ρ_ (assoc (S' ⊗ S) R' R) ≪≫ (λ_ (assoc (S' ⊗ S) R' R)).symm from whiskerRightIso_unit_symm_eq_of_triangle (assocUnit (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) (assocUnit_assocCounit_left (S' ⊗ S) R' R)]

theorem thetaHKD₁₆₇_eq_HKF₇₉_d (R R' S S' : B) : cyclicShiftThetaHKD₁₆₇ R R' S S' = cyclicShiftThetaHKF₇₉ R R' S S' := by
  rw [thetaHKD₁₆₇_eq_HKL₂₃₁, thetaHKL₂₃₁_eq_HKF₇₉g, thetaHKF₇₉g_eq_HKF₇₉]

/-- `HKD₁₆₈` with `HKD₁₆₇` replaced by `HKF₇₉`. -/
def cyclicShiftThetaHKD₁₆₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₇₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₈_eq_HKD₁₆₉ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₈ R R' S S' = cyclicShiftThetaHKD₁₆₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₈ cyclicShiftThetaHKD₁₆₉
  rw [thetaHKD₁₆₇_eq_HKF₇₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₂₆ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    tensorRightIso₆₆ (breenFramedIsoMirror R S S') R' ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((tensorRightIso₃₃ (hexR R S' S) R').symm) ((assocInv S' S R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R')) ((whiskerRightEquivUnit (assocUnit S' S R) R').symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₂₃` cut into segments. -/
def cyclicShiftThetaHKL₂₃₂ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≅
      ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₂₆ R R' S S') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ((hexR R (S' ⊗ S) R').symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₂₃_eq_HKL₂₃₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₂₃ R R' S S' = cyclicShiftThetaHKL₂₃₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₂₃ cyclicShiftThetaHKL₂₃₂ cyclicShiftThetaHKPair₃₇Y cyclicShiftThetaHKSeg₁₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₂₃_eq_HKL₂₃₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₂₃ R R' S S' = cyclicShiftThetaHKL₂₃₂ R R' S S' := by
  rw [thetaHKSeg₁₂₃_eq_HKL₂₃₂]

/-- `HKSeg₁₂₅` with `HKSeg₁₂₃` cut into segments. -/
def cyclicShiftThetaHKL₂₃₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₂₃₂ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₂₅_eq_HKL₂₃₃ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₂₅ R R' S S' = cyclicShiftThetaHKL₂₃₃ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₂₅ cyclicShiftThetaHKL₂₃₃
  rw [thetaHKSeg₁₂₃_eq_HKL₂₃₂_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₀ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ((hexR R (S' ⊗ S) R').symm)) ≪≫ whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₀x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) ((hexR R (S' ⊗ S) R').symm))

theorem thetaHKPair₄₀_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₀ R R' S S' = cyclicShiftThetaHKPair₄₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₈₀g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₆ R R' S S') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₀ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₃₃_eq_HKF₈₀g (R R' S S' : B) : cyclicShiftThetaHKL₂₃₃ R R' S S' = cyclicShiftThetaHKF₈₀g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₃₃ cyclicShiftThetaHKF₈₀g cyclicShiftThetaHKL₂₃₂ cyclicShiftThetaHKPair₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 2. -/
def cyclicShiftThetaHKF₈₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₆ R R' S S') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₄₀x R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₈₀g_eq_HKF₈₀ (R R' S S' : B) : cyclicShiftThetaHKF₈₀g R R' S S' = cyclicShiftThetaHKF₈₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₀g cyclicShiftThetaHKF₈₀
  rw [thetaHKPair₄₀_eq]

theorem thetaHKSeg₁₂₅_eq_HKF₈₀_d (R R' S S' : B) : cyclicShiftThetaHKSeg₁₂₅ R R' S S' = cyclicShiftThetaHKF₈₀ R R' S S' := by
  rw [thetaHKSeg₁₂₅_eq_HKL₂₃₃, thetaHKL₂₃₃_eq_HKF₈₀g, thetaHKF₈₀g_eq_HKF₈₀]

/-- `HKF₇₉` with `HKSeg₁₂₅` replaced by `HKF₈₀`. -/
def cyclicShiftThetaHKD₁₇₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₈₀ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) ≪≫ ρ_ (assoc (S' ⊗ S) R' R) ≪≫ (λ_ (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₇₉_eq_HKD₁₇₀ (R R' S S' : B) : cyclicShiftThetaHKF₇₉ R R' S S' = cyclicShiftThetaHKD₁₇₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₇₉ cyclicShiftThetaHKD₁₇₀
  rw [thetaHKSeg₁₂₅_eq_HKF₈₀_d]

/-- `HKD₁₆₉` with `HKF₇₉` replaced by `HKD₁₇₀`. -/
def cyclicShiftThetaHKD₁₇₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₇₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₆₉_eq_HKD₁₇₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₆₉ R R' S S' = cyclicShiftThetaHKD₁₇₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₆₉ cyclicShiftThetaHKD₁₇₁
  rw [thetaHKF₇₉_eq_HKD₁₇₀]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₂₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₇ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₂₆ R R' S S') (assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' S)) R') ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- `HKF₈₀` cut into segments. -/
def cyclicShiftThetaHKL₂₃₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexR R (S' ⊗ S) R').symm) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₈₀_eq_HKL₂₃₄ (R R' S S' : B) : cyclicShiftThetaHKF₈₀ R R' S S' = cyclicShiftThetaHKL₂₃₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₀ cyclicShiftThetaHKL₂₃₄ cyclicShiftThetaHKPair₄₀x cyclicShiftThetaHKSeg₁₂₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₈₀_eq_HKL₂₃₄_cut (R R' S S' : B) : cyclicShiftThetaHKF₈₀ R R' S S' = cyclicShiftThetaHKL₂₃₄ R R' S S' := by
  rw [thetaHKF₈₀_eq_HKL₂₃₄]

/-- `HKD₁₇₀` with `HKF₈₀` cut into segments. -/
def cyclicShiftThetaHKL₂₃₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₂₃₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) ≪≫ ρ_ (assoc (S' ⊗ S) R' R) ≪≫ (λ_ (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₀_eq_HKL₂₃₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₀ R R' S S' = cyclicShiftThetaHKL₂₃₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₀ cyclicShiftThetaHKL₂₃₅
  rw [thetaHKF₈₀_eq_HKL₂₃₄_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₄₁Y (R R' S S' : B) :
    assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R ≅
      assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    assocCounit (S' ⊗ S) R' R ≪⊗≫
    assocUnit S' S (R' ⊗ R) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₄₁ (R R' S S' : B) := whiskerRightIso ((hexR R (S' ⊗ S) R').symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₄₁Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₄₁x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₄₁Y R R' S S') ≪≫ whiskerRightIso ((hexR R (S' ⊗ S) R').symm) _

theorem thetaHKPair₄₁_eq (R R' S S' : B) : cyclicShiftThetaHKPair₄₁ R R' S S' = cyclicShiftThetaHKPair₄₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₈₁g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₂₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₂₃₅_eq_HKF₈₁g (R R' S S' : B) : cyclicShiftThetaHKL₂₃₅ R R' S S' = cyclicShiftThetaHKF₈₁g R R' S S' := by
  unfold cyclicShiftThetaHKL₂₃₅ cyclicShiftThetaHKF₈₁g cyclicShiftThetaHKL₂₃₄ cyclicShiftThetaHKPair₄₁ cyclicShiftThetaHKPair₄₁Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(R, ν_{S',S}, R')`, reduction step 2. -/
def cyclicShiftThetaHKF₈₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₂₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄₁x R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₈₁g_eq_HKF₈₁ (R R' S S' : B) : cyclicShiftThetaHKF₈₁g R R' S S' = cyclicShiftThetaHKF₈₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₈₁g cyclicShiftThetaHKF₈₁
  rw [thetaHKPair₄₁_eq]

theorem thetaHKD₁₇₀_eq_HKF₈₁_d (R R' S S' : B) : cyclicShiftThetaHKD₁₇₀ R R' S S' = cyclicShiftThetaHKF₈₁ R R' S S' := by
  rw [thetaHKD₁₇₀_eq_HKL₂₃₅, thetaHKL₂₃₅_eq_HKF₈₁g, thetaHKF₈₁g_eq_HKF₈₁]

/-- `HKD₁₇₁` with `HKD₁₇₀` replaced by `HKF₈₁`. -/
def cyclicShiftThetaHKD₁₇₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₈₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₇₁_eq_HKD₁₇₂ (R R' S S' : B) : cyclicShiftThetaHKD₁₇₁ R R' S S' = cyclicShiftThetaHKD₁₇₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₇₁ cyclicShiftThetaHKD₁₇₂
  rw [thetaHKD₁₇₀_eq_HKF₈₁_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₂₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₂₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftThetaHKPair₄₁Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKF₈₁` cut into segments. -/
def cyclicShiftThetaHKL₂₃₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₂₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexR R (S' ⊗ S) R').symm) (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
