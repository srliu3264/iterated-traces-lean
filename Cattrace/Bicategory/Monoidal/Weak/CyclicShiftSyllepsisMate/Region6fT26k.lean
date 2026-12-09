import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26j

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 11 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 1: slide assocUnit (S' ⊗ S) R' R after, then cancel; cancel (assocCounit (S' ⊗ S) R' R).symm with step 4 (right, 1 runs)
* reduction step 2: slide assocCounit (S ⊗ S') R' R before, then cancel; cancel assocUnit (S ⊗ S') R' R with step 2 (right, 1 runs)
* the three slides of `R` elementarised: BRK-A′ and BRK-A frame-free (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`), YB-R
* reduction step 1: slide assocCounit (S' ⊗ S) R' R after, then cancel; cancel assocUnit (S' ⊗ S) R' R with step 15 (right, 1 runs)
* reduction step 2: exchange blocks [8,12) and [12,13) (L) to enable a cancellation
* reduction step 3: slide assocUnit (S ⊗ S') R' R after, then cancel; cancel (hexR R (S ⊗ S') R').symm with step 14 (right, 1 runs)

Continued in Region6fT26l.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₇_eq_HKF₅₈g (R R' S S' : B) : cyclicShiftThetaHKF₅₇ R R' S S' = cyclicShiftThetaHKF₅₈g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₇ cyclicShiftThetaHKF₅₈g cyclicShiftThetaHKPair₂₉ cyclicShiftThetaHKPair₂₉Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 1. -/
def cyclicShiftThetaHKF₅₈ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (cyclicShiftThetaHKPair₂₉x R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₈g_eq_HKF₅₈ (R R' S S' : B) : cyclicShiftThetaHKF₅₈g R R' S S' = cyclicShiftThetaHKF₅₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₈g cyclicShiftThetaHKF₅₈
  rw [thetaHKPair₂₉_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₂₁ (R R' S S' : B) := ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (assocCounit (S' ⊗ S) R' R)

theorem thetaHKPairC₂₁_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₂₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₉g (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (cyclicShiftThetaHKPair₂₉Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (cyclicShiftThetaHKPairC₂₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₈_eq_HKF₅₉g (R R' S S' : B) : cyclicShiftThetaHKF₅₈ R R' S S' = cyclicShiftThetaHKF₅₉g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₈ cyclicShiftThetaHKF₅₉g cyclicShiftThetaHKPair₂₉x cyclicShiftThetaHKPairC₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 1. -/
def cyclicShiftThetaHKF₅₉ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (cyclicShiftThetaHKPair₂₉Y R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₉g_eq_HKF₅₉ (R R' S S' : B) : cyclicShiftThetaHKF₅₉g R R' S S' = cyclicShiftThetaHKF₅₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₉g cyclicShiftThetaHKF₅₉
  rw [thetaHKPairC₂₁_eq]

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₀g (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (assocNat (braid S S') (𝟙 R') (𝟙 R)) ≪⊗≫
    whiskerRightIso (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R) ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) (assocCounit (S ⊗ S') R' R) ≪≫ ρ_ (assoc (S ⊗ S') R' R) ≪≫ (λ_ (assoc (S ⊗ S') R' R)).symm) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₉_eq_HKF₆₀g (R R' S S' : B) : cyclicShiftThetaHKF₅₉ R R' S S' = cyclicShiftThetaHKF₆₀g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₉ cyclicShiftThetaHKF₆₀g cyclicShiftThetaHKPair₂₉Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 2. -/
def cyclicShiftThetaHKF₆₀ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (assocNat (braid S S') (𝟙 R') (𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit (S ⊗ S') R' R).symm) (assoc (S ⊗ S') R' R)) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₀g_eq_HKF₆₀ (R R' S S' : B) : cyclicShiftThetaHKF₆₀g R R' S S' = cyclicShiftThetaHKF₆₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₀g cyclicShiftThetaHKF₆₀
  rw [show α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R) ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) (assocCounit (S ⊗ S') R' R) ≪≫ ρ_ (assoc (S ⊗ S') R' R) ≪≫ (λ_ (assoc (S ⊗ S') R' R)).symm = whiskerRightIso ((assocUnit (S ⊗ S') R' R).symm) (assoc (S ⊗ S') R' R) from (whiskerRightIso_unit_symm_eq_of_triangle (assocUnit (S ⊗ S') R' R) (assocCounit (S ⊗ S') R' R) (assocUnit_assocCounit_left (S ⊗ S') R' R)).symm]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₀ (R R' S S' : B) := whiskerRightIso (assocUnit (S ⊗ S') R' R) _ ≪≫ whiskerLeftIso _ (assocNat (braid S S') (𝟙 R') (𝟙 R))

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₀x (R R' S S' : B) := whiskerLeftIso _ (assocNat (braid S S') (𝟙 R') (𝟙 R)) ≪≫ whiskerRightIso (assocUnit (S ⊗ S') R' R) _

theorem thetaHKPair₃₀_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₀ R R' S S' = cyclicShiftThetaHKPair₃₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₁g (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₃₀ R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit (S ⊗ S') R' R).symm) (assoc (S ⊗ S') R' R)) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₀_eq_HKF₆₁g (R R' S S' : B) : cyclicShiftThetaHKF₆₀ R R' S S' = cyclicShiftThetaHKF₆₁g R R' S S' := by
  unfold cyclicShiftThetaHKF₆₀ cyclicShiftThetaHKF₆₁g cyclicShiftThetaHKPair₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 2. -/
def cyclicShiftThetaHKF₆₁ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₃₀x R R' S S' ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit (S ⊗ S') R' R).symm) (assoc (S ⊗ S') R' R)) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₁g_eq_HKF₆₁ (R R' S S' : B) : cyclicShiftThetaHKF₆₁g R R' S S' = cyclicShiftThetaHKF₆₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₁g cyclicShiftThetaHKF₆₁
  rw [thetaHKPair₃₀_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₂₂ (R R' S S' : B) := (assocUnit (S ⊗ S') R' R) ≪≫ ((assocUnit (S ⊗ S') R' R).symm)

theorem thetaHKPairC₂₂_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₂₂ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₂g (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    assocNat (braid S S') (𝟙 R') (𝟙 R) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPairC₂₂ R R' S S') (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₁_eq_HKF₆₂g (R R' S S' : B) : cyclicShiftThetaHKF₆₁ R R' S S' = cyclicShiftThetaHKF₆₂g R R' S S' := by
  unfold cyclicShiftThetaHKF₆₁ cyclicShiftThetaHKF₆₂g cyclicShiftThetaHKPair₃₀x cyclicShiftThetaHKPairC₂₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 2. -/
def cyclicShiftThetaHKF₆₂ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    assocNat (braid S S') (𝟙 R') (𝟙 R) ≪⊗≫
    whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₂g_eq_HKF₆₂ (R R' S S' : B) : cyclicShiftThetaHKF₆₂g R R' S S' = cyclicShiftThetaHKF₆₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₂g cyclicShiftThetaHKF₆₂
  rw [thetaHKPairC₂₂_eq]

/-- The cell `assocNat (braid S S') (𝟙 R') (𝟙 R)` as a chain of one cell. -/
def cyclicShiftThetaHKM₃ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    assocNat (braid S S') (𝟙 R') (𝟙 R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₂_eq_HKM₃ (R R' S S' : B) : cyclicShiftThetaHKF₆₂ R R' S S' = cyclicShiftThetaHKM₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₂ cyclicShiftThetaHKM₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKM₁_eq_HKM₃ (R R' S S' : B) : cyclicShiftThetaHKM₁ R R' S S' = cyclicShiftThetaHKM₃ R R' S S' := by
  rw [thetaHKM₁_eq_HKM₂, thetaHKM₂_eq_HKF₅₇g, thetaHKF₅₇g_eq_HKF₅₇, thetaHKF₅₇_eq_HKF₅₈g, thetaHKF₅₈g_eq_HKF₅₈, thetaHKF₅₈_eq_HKF₅₉g, thetaHKF₅₉g_eq_HKF₅₉, thetaHKF₅₉_eq_HKF₆₀g, thetaHKF₆₀g_eq_HKF₆₀, thetaHKF₆₀_eq_HKF₆₁g, thetaHKF₆₁g_eq_HKF₆₁, thetaHKF₆₁_eq_HKF₆₂g, thetaHKF₆₂g_eq_HKF₆₂, thetaHKF₆₂_eq_HKM₃]

set_option linter.unusedSimpArgs false in
/-- `assocNat (braid S S') (𝟙 R') (𝟙 R)` is its mate chain `cyclicShiftThetaHKM₁`. -/
theorem thetaHKM₁_nat (R R' S S' : B) :
    assocNat (braid S S') (𝟙 R') (𝟙 R) = cyclicShiftThetaHKM₁ R R' S S' := by
  rw [thetaHKM₁_eq_HKM₃]
  unfold cyclicShiftThetaHKM₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `assocNat (braid S S') (𝟙 R') (𝟙 R)` replaced by its mate chain. -/
def cyclicShiftThetaHKN₅ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKM₁ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₂₇_eq_HKN₅ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₇ R R' S S' = cyclicShiftThetaHKN₅ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₇ cyclicShiftThetaHKN₅
  rw [thetaHKM₁_nat R R' S S']

/-- `HKPair₄Y` with `HKSeg₂₇` replaced by `HKN₅`. -/
def cyclicShiftThetaHKD₇₈ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKN₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHKPair₄Y_eq_HKD₇₈ (R R' S S' : B) : cyclicShiftThetaHKPair₄Y R R' S S' = cyclicShiftThetaHKD₇₈ R R' S S' := by
  unfold cyclicShiftThetaHKPair₄Y cyclicShiftThetaHKD₇₈
  rw [thetaHKSeg₂₇_eq_HKN₅]

/-- `HKSeg₁₀₃` with `HKPair₄Y` replaced by `HKD₇₈`. -/
def cyclicShiftThetaHKD₇₉ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₈₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₇₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₀₃_eq_HKD₇₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₀₃ R R' S S' = cyclicShiftThetaHKD₇₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₀₃ cyclicShiftThetaHKD₇₉
  rw [thetaHKPair₄Y_eq_HKD₇₈]

/-- `HKPair₂₇Y` with `HKSeg₁₀₃` replaced by `HKD₇₉`. -/
def cyclicShiftThetaHKD₈₀ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKD₇₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKPair₂₇Y_eq_HKD₈₀ (R R' S S' : B) : cyclicShiftThetaHKPair₂₇Y R R' S S' = cyclicShiftThetaHKD₈₀ R R' S S' := by
  unfold cyclicShiftThetaHKPair₂₇Y cyclicShiftThetaHKD₈₀
  rw [thetaHKSeg₁₀₃_eq_HKD₇₉]

/-- `HKF₅₆` with `HKPair₂₇Y` replaced by `HKD₈₀`. -/
def cyclicShiftThetaHKD₈₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₈₀ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₆_eq_HKD₈₁ (R R' S S' : B) : cyclicShiftThetaHKF₅₆ R R' S S' = cyclicShiftThetaHKD₈₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₆ cyclicShiftThetaHKD₈₁
  rw [thetaHKPair₂₇Y_eq_HKD₈₀]

/-- `HKD₇₅` with `HKF₅₆` replaced by `HKD₈₁`. -/
def cyclicShiftThetaHKD₈₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₈₁ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₅_eq_HKD₈₂ (R R' S S' : B) : cyclicShiftThetaHKD₇₅ R R' S S' = cyclicShiftThetaHKD₈₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₅ cyclicShiftThetaHKD₈₂
  rw [thetaHKF₅₆_eq_HKD₈₁]

/-- `HKD₇₆` with `HKD₇₅` replaced by `HKD₈₂`. -/
def cyclicShiftThetaHKD₈₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₈₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₆_eq_HKD₈₃ (R R' S S' : B) : cyclicShiftThetaHKD₇₆ R R' S S' = cyclicShiftThetaHKD₈₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₆ cyclicShiftThetaHKD₈₃
  rw [thetaHKD₇₅_eq_HKD₈₂]

/-- `HKD₇₇` with `HKD₇₆` replaced by `HKD₈₃`. -/
def cyclicShiftThetaHKD₈₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₈₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₇_eq_HKD₈₄ (R R' S S' : B) : cyclicShiftThetaHKD₇₇ R R' S S' = cyclicShiftThetaHKD₈₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₇ cyclicShiftThetaHKD₈₄
  rw [thetaHKD₇₆_eq_HKD₈₃]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₅ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    Iso.refl _

/-- `HKM₁` cut into segments. -/
def cyclicShiftThetaHKL₁₈₇ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₅ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKM₁_eq_HKL₁₈₇ (R R' S S' : B) : cyclicShiftThetaHKM₁ R R' S S' = cyclicShiftThetaHKL₁₈₇ R R' S S' := by
  unfold cyclicShiftThetaHKM₁ cyclicShiftThetaHKL₁₈₇ cyclicShiftThetaHKSeg₁₀₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKM₁_eq_HKL₁₈₇_cut (R R' S S' : B) : cyclicShiftThetaHKM₁ R R' S S' = cyclicShiftThetaHKL₁₈₇ R R' S S' := by
  rw [thetaHKM₁_eq_HKL₁₈₇]

/-- `HKN₅` with `HKM₁` cut into segments. -/
def cyclicShiftThetaHKL₁₈₈ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKL₁₈₇ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKN₅_eq_HKL₁₈₈ (R R' S S' : B) : cyclicShiftThetaHKN₅ R R' S S' = cyclicShiftThetaHKL₁₈₈ R R' S S' := by
  unfold cyclicShiftThetaHKN₅ cyclicShiftThetaHKL₁₈₈
  rw [thetaHKM₁_eq_HKL₁₈₇_cut]

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₃g (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₅ R R' S S') (assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (whiskerRightIso (assocCounit (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₈₈_eq_HKF₆₃g (R R' S S' : B) : cyclicShiftThetaHKL₁₈₈ R R' S S' = cyclicShiftThetaHKF₆₃g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₈₈ cyclicShiftThetaHKF₆₃g cyclicShiftThetaHKL₁₈₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 1. -/
def cyclicShiftThetaHKF₆₃ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (assocUnit (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₅ R R' S S') (assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (α_ (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assocInv (S' ⊗ S) R' R) ((assocUnit (S' ⊗ S) R' R).symm) ≪≫ ρ_ (assocInv (S' ⊗ S) R' R) ≪≫ (λ_ (assocInv (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₃g_eq_HKF₆₃ (R R' S S' : B) : cyclicShiftThetaHKF₆₃g R R' S S' = cyclicShiftThetaHKF₆₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₃g cyclicShiftThetaHKF₆₃
  rw [show whiskerRightIso (assocCounit (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) = α_ (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assocInv (S' ⊗ S) R' R) ((assocUnit (S' ⊗ S) R' R).symm) ≪≫ ρ_ (assocInv (S' ⊗ S) R' R) ≪≫ (λ_ (assocInv (S' ⊗ S) R' R)).symm from whiskerRightIso_unit_symm_eq_of_triangle ((assocCounit (S' ⊗ S) R' R).symm) ((assocUnit (S' ⊗ S) R' R).symm) ((by have h := (assocInvAdj (S' ⊗ S) R' R).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

theorem thetaHKN₅_eq_HKF₆₃_d (R R' S S' : B) : cyclicShiftThetaHKN₅ R R' S S' = cyclicShiftThetaHKF₆₃ R R' S S' := by
  rw [thetaHKN₅_eq_HKL₁₈₈, thetaHKL₁₈₈_eq_HKF₆₃g, thetaHKF₆₃g_eq_HKF₆₃]

/-- `HKD₇₈` with `HKN₅` replaced by `HKF₆₃`. -/
def cyclicShiftThetaHKD₈₅ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKF₆₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₈_eq_HKD₈₅ (R R' S S' : B) : cyclicShiftThetaHKD₇₈ R R' S S' = cyclicShiftThetaHKD₈₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₈ cyclicShiftThetaHKD₈₅
  rw [thetaHKN₅_eq_HKF₆₃_d]

/-- `HKD₇₉` with `HKD₇₈` replaced by `HKD₈₅`. -/
def cyclicShiftThetaHKD₈₆ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₈₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₈₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₉_eq_HKD₈₆ (R R' S S' : B) : cyclicShiftThetaHKD₇₉ R R' S S' = cyclicShiftThetaHKD₈₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₉ cyclicShiftThetaHKD₈₆
  rw [thetaHKD₇₈_eq_HKD₈₅]

/-- `HKD₈₀` with `HKD₇₉` replaced by `HKD₈₆`. -/
def cyclicShiftThetaHKD₈₇ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKD₈₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₀_eq_HKD₈₇ (R R' S S' : B) : cyclicShiftThetaHKD₈₀ R R' S S' = cyclicShiftThetaHKD₈₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₀ cyclicShiftThetaHKD₈₇
  rw [thetaHKD₇₉_eq_HKD₈₆]

/-- `HKD₈₁` with `HKD₈₀` replaced by `HKD₈₇`. -/
def cyclicShiftThetaHKD₈₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₈₇ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₁_eq_HKD₈₈ (R R' S S' : B) : cyclicShiftThetaHKD₈₁ R R' S S' = cyclicShiftThetaHKD₈₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₁ cyclicShiftThetaHKD₈₈
  rw [thetaHKD₈₀_eq_HKD₈₇]

/-- `HKD₈₂` with `HKD₈₁` replaced by `HKD₈₈`. -/
def cyclicShiftThetaHKD₈₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₈₈ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₂_eq_HKD₈₉ (R R' S S' : B) : cyclicShiftThetaHKD₈₂ R R' S S' = cyclicShiftThetaHKD₈₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₂ cyclicShiftThetaHKD₈₉
  rw [thetaHKD₈₁_eq_HKD₈₈]

/-- `HKD₈₃` with `HKD₈₂` replaced by `HKD₈₉`. -/
def cyclicShiftThetaHKD₉₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₈₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₃_eq_HKD₉₀ (R R' S S' : B) : cyclicShiftThetaHKD₈₃ R R' S S' = cyclicShiftThetaHKD₉₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₃ cyclicShiftThetaHKD₉₀
  rw [thetaHKD₈₂_eq_HKD₈₉]

/-- `HKD₈₄` with `HKD₈₃` replaced by `HKD₉₀`. -/
def cyclicShiftThetaHKD₉₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₉₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₄_eq_HKD₉₁ (R R' S S' : B) : cyclicShiftThetaHKD₈₄ R R' S S' = cyclicShiftThetaHKD₉₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₄ cyclicShiftThetaHKD₉₁
  rw [thetaHKD₈₃_eq_HKD₉₀]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₁ (R R' S S' : B) := whiskerLeftIso _ (assocUnit (S' ⊗ S) R' R) ≪≫ whiskerRightIso (cyclicShiftThetaHKSeg₁₀₅ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₁x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKSeg₁₀₅ R R' S S') _ ≪≫ whiskerLeftIso _ (assocUnit (S' ⊗ S) R' R)

theorem thetaHKPair₃₁_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₁ R R' S S' = cyclicShiftThetaHKPair₃₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₄g (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (cyclicShiftThetaHKPair₃₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (α_ (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assocInv (S' ⊗ S) R' R) ((assocUnit (S' ⊗ S) R' R).symm) ≪≫ ρ_ (assocInv (S' ⊗ S) R' R) ≪≫ (λ_ (assocInv (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₃_eq_HKF₆₄g (R R' S S' : B) : cyclicShiftThetaHKF₆₃ R R' S S' = cyclicShiftThetaHKF₆₄g R R' S S' := by
  unfold cyclicShiftThetaHKF₆₃ cyclicShiftThetaHKF₆₄g cyclicShiftThetaHKPair₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 1. -/
def cyclicShiftThetaHKF₆₄ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (cyclicShiftThetaHKPair₃₁x R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (α_ (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) ≪≫ whiskerLeftIso (assocInv (S' ⊗ S) R' R) ((assocUnit (S' ⊗ S) R' R).symm) ≪≫ ρ_ (assocInv (S' ⊗ S) R' R) ≪≫ (λ_ (assocInv (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₄g_eq_HKF₆₄ (R R' S S' : B) : cyclicShiftThetaHKF₆₄g R R' S S' = cyclicShiftThetaHKF₆₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₄g cyclicShiftThetaHKF₆₄
  rw [thetaHKPair₃₁_eq]

theorem thetaHKF₆₃_eq_HKF₆₄_d (R R' S S' : B) : cyclicShiftThetaHKF₆₃ R R' S S' = cyclicShiftThetaHKF₆₄ R R' S S' := by
  rw [thetaHKF₆₃_eq_HKF₆₄g, thetaHKF₆₄g_eq_HKF₆₄]

/-- `HKD₈₅` with `HKF₆₃` replaced by `HKF₆₄`. -/
def cyclicShiftThetaHKD₉₂ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKF₆₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₅_eq_HKD₉₂ (R R' S S' : B) : cyclicShiftThetaHKD₈₅ R R' S S' = cyclicShiftThetaHKD₉₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₅ cyclicShiftThetaHKD₉₂
  rw [thetaHKF₆₃_eq_HKF₆₄_d]

/-- `HKD₈₆` with `HKD₈₅` replaced by `HKD₉₂`. -/
def cyclicShiftThetaHKD₉₃ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₈₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₉₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₆_eq_HKD₉₃ (R R' S S' : B) : cyclicShiftThetaHKD₈₆ R R' S S' = cyclicShiftThetaHKD₉₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₆ cyclicShiftThetaHKD₉₃
  rw [thetaHKD₈₅_eq_HKD₉₂]

/-- `HKD₈₇` with `HKD₈₆` replaced by `HKD₉₃`. -/
def cyclicShiftThetaHKD₉₄ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKD₉₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₇_eq_HKD₉₄ (R R' S S' : B) : cyclicShiftThetaHKD₈₇ R R' S S' = cyclicShiftThetaHKD₉₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₇ cyclicShiftThetaHKD₉₄
  rw [thetaHKD₈₆_eq_HKD₉₃]

/-- `HKD₈₈` with `HKD₈₇` replaced by `HKD₉₄`. -/
def cyclicShiftThetaHKD₉₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₉₄ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₈_eq_HKD₉₅ (R R' S S' : B) : cyclicShiftThetaHKD₈₈ R R' S S' = cyclicShiftThetaHKD₉₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₈ cyclicShiftThetaHKD₉₅
  rw [thetaHKD₈₇_eq_HKD₉₄]

/-- `HKD₈₉` with `HKD₈₈` replaced by `HKD₉₅`. -/
def cyclicShiftThetaHKD₉₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₉₅ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₈₉_eq_HKD₉₆ (R R' S S' : B) : cyclicShiftThetaHKD₈₉ R R' S S' = cyclicShiftThetaHKD₉₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₈₉ cyclicShiftThetaHKD₉₆
  rw [thetaHKD₈₈_eq_HKD₉₅]

/-- `HKD₉₀` with `HKD₈₉` replaced by `HKD₉₆`. -/
def cyclicShiftThetaHKD₉₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₉₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₀_eq_HKD₉₇ (R R' S S' : B) : cyclicShiftThetaHKD₉₀ R R' S S' = cyclicShiftThetaHKD₉₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₀ cyclicShiftThetaHKD₉₇
  rw [thetaHKD₈₉_eq_HKD₉₆]

/-- `HKD₉₁` with `HKD₉₀` replaced by `HKD₉₇`. -/
def cyclicShiftThetaHKD₉₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₉₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₁_eq_HKD₉₈ (R R' S S' : B) : cyclicShiftThetaHKD₉₁ R R' S S' = cyclicShiftThetaHKD₉₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₁ cyclicShiftThetaHKD₉₈
  rw [thetaHKD₉₀_eq_HKD₉₇]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₂₃ (R R' S S' : B) := (assocUnit (S' ⊗ S) R' R) ≪≫ ((assocUnit (S' ⊗ S) R' R).symm)

theorem thetaHKPairC₂₃_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₂₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₅g (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (cyclicShiftThetaHKSeg₁₀₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) (cyclicShiftThetaHKPairC₂₃ R R' S S') ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₄_eq_HKF₆₅g (R R' S S' : B) : cyclicShiftThetaHKF₆₄ R R' S S' = cyclicShiftThetaHKF₆₅g R R' S S' := by
  unfold cyclicShiftThetaHKF₆₄ cyclicShiftThetaHKF₆₅g cyclicShiftThetaHKPair₃₁x cyclicShiftThetaHKPairC₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 1. -/
def cyclicShiftThetaHKF₆₅ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (cyclicShiftThetaHKSeg₁₀₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) (Iso.refl (𝟙 _)) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₅g_eq_HKF₆₅ (R R' S S' : B) : cyclicShiftThetaHKF₆₅g R R' S S' = cyclicShiftThetaHKF₆₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₅g cyclicShiftThetaHKF₆₅
  rw [thetaHKPairC₂₃_eq]

theorem thetaHKF₆₄_eq_HKF₆₅_d (R R' S S' : B) : cyclicShiftThetaHKF₆₄ R R' S S' = cyclicShiftThetaHKF₆₅ R R' S S' := by
  rw [thetaHKF₆₄_eq_HKF₆₅g, thetaHKF₆₅g_eq_HKF₆₅]

/-- `HKD₉₂` with `HKF₆₄` replaced by `HKF₆₅`. -/
def cyclicShiftThetaHKD₉₉ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKF₆₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₂_eq_HKD₉₉ (R R' S S' : B) : cyclicShiftThetaHKD₉₂ R R' S S' = cyclicShiftThetaHKD₉₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₂ cyclicShiftThetaHKD₉₉
  rw [thetaHKF₆₄_eq_HKF₆₅_d]

/-- `HKD₉₃` with `HKD₉₂` replaced by `HKD₉₉`. -/
def cyclicShiftThetaHKD₁₀₀ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₈₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₉₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₃_eq_HKD₁₀₀ (R R' S S' : B) : cyclicShiftThetaHKD₉₃ R R' S S' = cyclicShiftThetaHKD₁₀₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₃ cyclicShiftThetaHKD₁₀₀
  rw [thetaHKD₉₂_eq_HKD₉₉]

/-- `HKD₉₄` with `HKD₉₃` replaced by `HKD₁₀₀`. -/
def cyclicShiftThetaHKD₁₀₁ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKD₁₀₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₄_eq_HKD₁₀₁ (R R' S S' : B) : cyclicShiftThetaHKD₉₄ R R' S S' = cyclicShiftThetaHKD₁₀₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₄ cyclicShiftThetaHKD₁₀₁
  rw [thetaHKD₉₃_eq_HKD₁₀₀]

/-- `HKD₉₅` with `HKD₉₄` replaced by `HKD₁₀₁`. -/
def cyclicShiftThetaHKD₁₀₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₁₀₁ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₅_eq_HKD₁₀₂ (R R' S S' : B) : cyclicShiftThetaHKD₉₅ R R' S S' = cyclicShiftThetaHKD₁₀₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₅ cyclicShiftThetaHKD₁₀₂
  rw [thetaHKD₉₄_eq_HKD₁₀₁]

/-- `HKD₉₆` with `HKD₉₅` replaced by `HKD₁₀₂`. -/
def cyclicShiftThetaHKD₁₀₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₀₂ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₆_eq_HKD₁₀₃ (R R' S S' : B) : cyclicShiftThetaHKD₉₆ R R' S S' = cyclicShiftThetaHKD₁₀₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₆ cyclicShiftThetaHKD₁₀₃
  rw [thetaHKD₉₅_eq_HKD₁₀₂]

/-- `HKD₉₇` with `HKD₉₆` replaced by `HKD₁₀₃`. -/
def cyclicShiftThetaHKD₁₀₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₀₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₇_eq_HKD₁₀₄ (R R' S S' : B) : cyclicShiftThetaHKD₉₇ R R' S S' = cyclicShiftThetaHKD₁₀₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₇ cyclicShiftThetaHKD₁₀₄
  rw [thetaHKD₉₆_eq_HKD₁₀₃]

/-- `HKD₉₈` with `HKD₉₇` replaced by `HKD₁₀₄`. -/
def cyclicShiftThetaHKD₁₀₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₀₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₈_eq_HKD₁₀₅ (R R' S S' : B) : cyclicShiftThetaHKD₉₈ R R' S S' = cyclicShiftThetaHKD₁₀₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₈ cyclicShiftThetaHKD₁₀₅
  rw [thetaHKD₉₇_eq_HKD₁₀₄]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₆ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')))) ≪⊗≫
    whiskerRightIso ((tensorRightIso₃₃ (hexR R S S') R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S S' R R') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ((whiskerRightIso (tensorIdLeft S S' (braid R R')).symm (assoc S S' (R' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexR R (S ⊗ S') R').symm) (assoc S S' (R' ⊗ R))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₇ (R R' S S' : B) :
    assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≅
      (assoc S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) ((assocUnit S (S' ⊗ R') R).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₆` cut into segments. -/
def cyclicShiftThetaHKL₁₈₉ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (cyclicShiftThetaHKSeg₁₀₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₈₆_eq_HKL₁₈₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₈₆ R R' S S' = cyclicShiftThetaHKL₁₈₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₈₆ cyclicShiftThetaHKL₁₈₉ cyclicShiftThetaHKSeg₁₀₆ cyclicShiftThetaHKSeg₁₀₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₈₆_eq_HKL₁₈₉_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₈₆ R R' S S' = cyclicShiftThetaHKL₁₈₉ R R' S S' := by
  rw [thetaHKSeg₈₆_eq_HKL₁₈₉]

/-- `HKD₁₀₀` with `HKSeg₈₆` cut into segments. -/
def cyclicShiftThetaHKL₁₉₀ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₁₈₉ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₉₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₀_eq_HKL₁₉₀ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₀ R R' S S' = cyclicShiftThetaHKL₁₉₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₀ cyclicShiftThetaHKL₁₉₀
  rw [thetaHKSeg₈₆_eq_HKL₁₈₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₈ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R) ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- `HKF₆₅` cut into segments. -/
def cyclicShiftThetaHKL₁₉₁ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₅_eq_HKL₁₉₁ (R R' S S' : B) : cyclicShiftThetaHKF₆₅ R R' S S' = cyclicShiftThetaHKL₁₉₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₅ cyclicShiftThetaHKL₁₉₁ cyclicShiftThetaHKSeg₁₀₅ cyclicShiftThetaHKSeg₁₀₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₆₅_eq_HKL₁₉₁_cut (R R' S S' : B) : cyclicShiftThetaHKF₆₅ R R' S S' = cyclicShiftThetaHKL₁₉₁ R R' S S' := by
  rw [thetaHKF₆₅_eq_HKL₁₉₁]

/-- `HKD₉₉` with `HKF₆₅` cut into segments. -/
def cyclicShiftThetaHKL₁₉₂ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKL₁₉₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₉₉_eq_HKL₁₉₂ (R R' S S' : B) : cyclicShiftThetaHKD₉₉ R R' S S' = cyclicShiftThetaHKL₁₉₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₉₉ cyclicShiftThetaHKL₁₉₂
  rw [thetaHKF₆₅_eq_HKL₁₉₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₉ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₉ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- `HKD₉₉` cut into segments. -/
def cyclicShiftThetaHKL₁₉₃ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₉₂_eq_HKL₁₉₃ (R R' S S' : B) : cyclicShiftThetaHKL₁₉₂ R R' S S' = cyclicShiftThetaHKL₁₉₃ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₉₂ cyclicShiftThetaHKL₁₉₃ cyclicShiftThetaHKL₁₉₁ cyclicShiftThetaHKSeg₁₀₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKD₉₉_eq_HKL₁₉₃_cut (R R' S S' : B) : cyclicShiftThetaHKD₉₉ R R' S S' = cyclicShiftThetaHKL₁₉₃ R R' S S' := by
  rw [thetaHKD₉₉_eq_HKL₁₉₂, thetaHKL₁₉₂_eq_HKL₁₉₃]

/-- `HKD₁₀₀` with `HKD₉₉` cut into segments. -/
def cyclicShiftThetaHKL₁₉₄ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₁₈₉ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₁₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₉₀_eq_HKL₁₉₄ (R R' S S' : B) : cyclicShiftThetaHKL₁₉₀ R R' S S' = cyclicShiftThetaHKL₁₉₄ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₉₀ cyclicShiftThetaHKL₁₉₄
  rw [thetaHKD₉₉_eq_HKL₁₉₃_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₃₂X (R R' S S' : B) :
    assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₇ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    (whiskerRightEquivUnit (assocUnit S S' R') R).symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₂ (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₃₂X R R' S S') ≪≫ whiskerRightIso (assocUnit (S ⊗ S') R' R) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₂x (R R' S S' : B) := whiskerRightIso (assocUnit (S ⊗ S') R' R) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₃₂X R R' S S')

theorem thetaHKPair₃₂_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₂ R R' S S' = cyclicShiftThetaHKPair₃₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₆g (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₃₂ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₉₄_eq_HKF₆₆g (R R' S S' : B) : cyclicShiftThetaHKL₁₉₄ R R' S S' = cyclicShiftThetaHKF₆₆g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₉₄ cyclicShiftThetaHKF₆₆g cyclicShiftThetaHKL₁₈₉ cyclicShiftThetaHKSeg₁₀₇ cyclicShiftThetaHKL₁₉₃ cyclicShiftThetaHKPair₃₂ cyclicShiftThetaHKPair₃₂X cyclicShiftThetaHKSeg₁₀₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 2. -/
def cyclicShiftThetaHKF₆₆ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₃₂x R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₆g_eq_HKF₆₆ (R R' S S' : B) : cyclicShiftThetaHKF₆₆g R R' S S' = cyclicShiftThetaHKF₆₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₆g cyclicShiftThetaHKF₆₆
  rw [thetaHKPair₃₂_eq]

theorem thetaHKD₁₀₀_eq_HKF₆₆_d (R R' S S' : B) : cyclicShiftThetaHKD₁₀₀ R R' S S' = cyclicShiftThetaHKF₆₆ R R' S S' := by
  rw [thetaHKD₁₀₀_eq_HKL₁₉₀, thetaHKL₁₉₀_eq_HKL₁₉₄, thetaHKL₁₉₄_eq_HKF₆₆g, thetaHKF₆₆g_eq_HKF₆₆]

/-- `HKD₁₀₁` with `HKD₁₀₀` replaced by `HKF₆₆`. -/
def cyclicShiftThetaHKD₁₀₆ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKF₆₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₁_eq_HKD₁₀₆ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₁ R R' S S' = cyclicShiftThetaHKD₁₀₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₁ cyclicShiftThetaHKD₁₀₆
  rw [thetaHKD₁₀₀_eq_HKF₆₆_d]

/-- `HKD₁₀₂` with `HKD₁₀₁` replaced by `HKD₁₀₆`. -/
def cyclicShiftThetaHKD₁₀₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₁₀₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₂_eq_HKD₁₀₇ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₂ R R' S S' = cyclicShiftThetaHKD₁₀₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₂ cyclicShiftThetaHKD₁₀₇
  rw [thetaHKD₁₀₁_eq_HKD₁₀₆]

/-- `HKD₁₀₃` with `HKD₁₀₂` replaced by `HKD₁₀₇`. -/
def cyclicShiftThetaHKD₁₀₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₀₇ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₃_eq_HKD₁₀₈ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₃ R R' S S' = cyclicShiftThetaHKD₁₀₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₃ cyclicShiftThetaHKD₁₀₈
  rw [thetaHKD₁₀₂_eq_HKD₁₀₇]

/-- `HKD₁₀₄` with `HKD₁₀₃` replaced by `HKD₁₀₈`. -/
def cyclicShiftThetaHKD₁₀₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₀₈ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₄_eq_HKD₁₀₉ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₄ R R' S S' = cyclicShiftThetaHKD₁₀₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₄ cyclicShiftThetaHKD₁₀₉
  rw [thetaHKD₁₀₃_eq_HKD₁₀₈]

/-- `HKD₁₀₅` with `HKD₁₀₄` replaced by `HKD₁₀₉`. -/
def cyclicShiftThetaHKD₁₁₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₀₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₅_eq_HKD₁₁₀ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₅ R R' S S' = cyclicShiftThetaHKD₁₁₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₅ cyclicShiftThetaHKD₁₁₀
  rw [thetaHKD₁₀₄_eq_HKD₁₀₉]

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₇g (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (whiskerRightIso (assocUnit (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHKPair₃₂X R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₆_eq_HKF₆₇g (R R' S S' : B) : cyclicShiftThetaHKF₆₆ R R' S S' = cyclicShiftThetaHKF₆₇g R R' S S' := by
  unfold cyclicShiftThetaHKF₆₆ cyclicShiftThetaHKF₆₇g cyclicShiftThetaHKPair₃₂x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 3. -/
def cyclicShiftThetaHKF₆₇ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHKPair₃₂X R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKF₆₇g_eq_HKF₆₇ (R R' S S' : B) : cyclicShiftThetaHKF₆₇g R R' S S' = cyclicShiftThetaHKF₆₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₇g cyclicShiftThetaHKF₆₇
  rw [show whiskerRightIso (assocUnit (S ⊗ S') R' R) (assoc (S ⊗ S') R' R) = λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S ⊗ S') R' R) (assocCounit (S ⊗ S') R' R) (assocUnit_assocCounit_left (S ⊗ S') R' R)]

theorem thetaHKF₆₆_eq_HKF₆₇_d (R R' S S' : B) : cyclicShiftThetaHKF₆₆ R R' S S' = cyclicShiftThetaHKF₆₇ R R' S S' := by
  rw [thetaHKF₆₆_eq_HKF₆₇g, thetaHKF₆₇g_eq_HKF₆₇]

/-- `HKD₁₀₆` with `HKF₆₆` replaced by `HKF₆₇`. -/
def cyclicShiftThetaHKD₁₁₁ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKF₆₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₆_eq_HKD₁₁₁ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₆ R R' S S' = cyclicShiftThetaHKD₁₁₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₆ cyclicShiftThetaHKD₁₁₁
  rw [thetaHKF₆₆_eq_HKF₆₇_d]

/-- `HKD₁₀₇` with `HKD₁₀₆` replaced by `HKD₁₁₁`. -/
def cyclicShiftThetaHKD₁₁₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKD₁₁₁ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₇_eq_HKD₁₁₂ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₇ R R' S S' = cyclicShiftThetaHKD₁₁₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₇ cyclicShiftThetaHKD₁₁₂
  rw [thetaHKD₁₀₆_eq_HKD₁₁₁]

/-- `HKD₁₀₈` with `HKD₁₀₇` replaced by `HKD₁₁₂`. -/
def cyclicShiftThetaHKD₁₁₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKD₁₁₂ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₈_eq_HKD₁₁₃ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₈ R R' S S' = cyclicShiftThetaHKD₁₁₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₈ cyclicShiftThetaHKD₁₁₃
  rw [thetaHKD₁₀₇_eq_HKD₁₁₂]

/-- `HKD₁₀₉` with `HKD₁₀₈` replaced by `HKD₁₁₃`. -/
def cyclicShiftThetaHKD₁₁₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₁₁₃ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₀₉_eq_HKD₁₁₄ (R R' S S' : B) : cyclicShiftThetaHKD₁₀₉ R R' S S' = cyclicShiftThetaHKD₁₁₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₀₉ cyclicShiftThetaHKD₁₁₄
  rw [thetaHKD₁₀₈_eq_HKD₁₁₃]

/-- `HKD₁₁₀` with `HKD₁₀₉` replaced by `HKD₁₁₄`. -/
def cyclicShiftThetaHKD₁₁₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₁₁₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₁₁₀_eq_HKD₁₁₅ (R R' S S' : B) : cyclicShiftThetaHKD₁₁₀ R R' S S' = cyclicShiftThetaHKD₁₁₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₁₁₀ cyclicShiftThetaHKD₁₁₅
  rw [thetaHKD₁₀₉_eq_HKD₁₁₄]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₁₀ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHKPair₃₂X R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₁₁ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKF₆₇` cut into segments. -/
def cyclicShiftThetaHKL₁₉₅ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₁₀ R R' S S') ≪⊗≫
    cyclicShiftThetaHKSeg₁₁₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₆₇_eq_HKL₁₉₅ (R R' S S' : B) : cyclicShiftThetaHKF₆₇ R R' S S' = cyclicShiftThetaHKL₁₉₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₆₇ cyclicShiftThetaHKL₁₉₅ cyclicShiftThetaHKSeg₁₁₀ cyclicShiftThetaHKSeg₁₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₆₇_eq_HKL₁₉₅_cut (R R' S S' : B) : cyclicShiftThetaHKF₆₇ R R' S S' = cyclicShiftThetaHKL₁₉₅ R R' S S' := by
  rw [thetaHKF₆₇_eq_HKL₁₉₅]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₁₂ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')))) ≪⊗≫
    whiskerRightIso ((tensorRightIso₃₃ (hexR R S S') R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S S' R R') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ((whiskerRightIso (tensorIdLeft S S' (braid R R')).symm (assoc S S' (R' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₀₆` cut into segments. -/
def cyclicShiftThetaHKL₁₉₆ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₁₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexR R (S ⊗ S') R').symm) (assoc S S' (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₀₆_eq_HKL₁₉₆ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₀₆ R R' S S' = cyclicShiftThetaHKL₁₉₆ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₀₆ cyclicShiftThetaHKL₁₉₆ cyclicShiftThetaHKSeg₁₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₀₆_eq_HKL₁₉₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₀₆ R R' S S' = cyclicShiftThetaHKL₁₉₆ R R' S S' := by
  rw [thetaHKSeg₁₀₆_eq_HKL₁₉₆]

/-- `HKSeg₁₁₀` with `HKSeg₁₀₆` cut into segments. -/
def cyclicShiftThetaHKL₁₉₇ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₉₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHKPair₃₂X R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₁₀_eq_HKL₁₉₇ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₁₀ R R' S S' = cyclicShiftThetaHKL₁₉₇ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₁₀ cyclicShiftThetaHKL₁₉₇
  rw [thetaHKSeg₁₀₆_eq_HKL₁₉₆_cut]

/-- `HKPair₃₂X` cut into segments. -/
def cyclicShiftThetaHKL₁₉₈ (R R' S S' : B) :
    assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≅
      𝟙 (((S ⊗ S') ⊗ R') ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    (whiskerRightEquivUnit (assocUnit S S' R') R).symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPair₃₂X_eq_HKL₁₉₈ (R R' S S' : B) : cyclicShiftThetaHKPair₃₂X R R' S S' = cyclicShiftThetaHKL₁₉₈ R R' S S' := by
  unfold cyclicShiftThetaHKPair₃₂X cyclicShiftThetaHKL₁₉₈ cyclicShiftThetaHKSeg₁₀₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₃₂X_eq_HKL₁₉₈_cut (R R' S S' : B) : cyclicShiftThetaHKPair₃₂X R R' S S' = cyclicShiftThetaHKL₁₉₈ R R' S S' := by
  rw [thetaHKPair₃₂X_eq_HKL₁₉₈]

/-- `HKSeg₁₁₀` with `HKPair₃₂X` cut into segments. -/
def cyclicShiftThetaHKL₁₉₉ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₉₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHKL₁₉₈ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₉₇_eq_HKL₁₉₉ (R R' S S' : B) : cyclicShiftThetaHKL₁₉₇ R R' S S' = cyclicShiftThetaHKL₁₉₉ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₉₇ cyclicShiftThetaHKL₁₉₉
  rw [thetaHKPair₃₂X_eq_HKL₁₉₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₁₃ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (hexR R (S ⊗ S') R') ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₂₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKSeg₁₀₉` cut into segments. -/
def cyclicShiftThetaHKL₂₀₀ (R R' S S' : B) :
    assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R) ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₁₃ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₁₀₉_eq_HKL₂₀₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₀₉ R R' S S' = cyclicShiftThetaHKL₂₀₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₀₉ cyclicShiftThetaHKL₂₀₀ cyclicShiftThetaHKSeg₁₀₈ cyclicShiftThetaHKSeg₁₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₁₀₉_eq_HKL₂₀₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₁₀₉ R R' S S' = cyclicShiftThetaHKL₂₀₀ R R' S S' := by
  rw [thetaHKSeg₁₀₉_eq_HKL₂₀₀]

/-- `HKSeg₁₁₀` with `HKSeg₁₀₉` cut into segments. -/
def cyclicShiftThetaHKL₂₀₁ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₉₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso (λ_ (assoc (S ⊗ S') R' R) ≪≫ (ρ_ (assoc (S ⊗ S') R' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R' R) ((assocCounit (S ⊗ S') R' R).symm) ≪≫ (α_ (assoc (S ⊗ S') R' R) (assocInv (S ⊗ S') R' R) (assoc (S ⊗ S') R' R)).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftThetaHKL₁₉₈ R R' S S') (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₂₀₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₉₉_eq_HKL₂₀₁ (R R' S S' : B) : cyclicShiftThetaHKL₁₉₉ R R' S S' = cyclicShiftThetaHKL₂₀₁ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₉₉ cyclicShiftThetaHKL₂₀₁
  rw [thetaHKSeg₁₀₉_eq_HKL₂₀₀_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₃₃Y (R R' S S' : B) :
    assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit (S ⊗ S') R' R).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((assocUnit S (S' ⊗ R') R).symm) ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R') R).symm) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    (assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₃₃ (R R' S S' : B) := whiskerRightIso ((hexR R (S ⊗ S') R').symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₃₃Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₃₃x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₃₃Y R R' S S') ≪≫ whiskerRightIso ((hexR R (S ⊗ S') R').symm) _

theorem thetaHKPair₃₃_eq (R R' S S' : B) : cyclicShiftThetaHKPair₃₃ R R' S S' = cyclicShiftThetaHKPair₃₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After the mate form of `assocNat (b_{S,S'}, U_{R'}, U_R)`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₆₈g (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ ((braid S S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ assocInv (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₁₂ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₃₃ R R' S S') ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₁₃ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
