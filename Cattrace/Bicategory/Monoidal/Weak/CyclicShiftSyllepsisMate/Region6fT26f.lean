import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26e

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 6 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 11: exchange blocks [8,9) and [9,10) (R) to enable a cancellation
* reduction step 12: slide (assocCounit R (S ⊗ S') R').symm before, then cancel; cancel whiskerRightEquivCounit (assocCounit R S S') R' with step 10 (left, 1 runs)
* reduction step 13: cancel (pentagonator R S S' R').symm with step 9 (right, 1 runs)

Continued in Region6fT26g.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₂₁_eq_HKL₉₇ (R R' S S' : B) : cyclicShiftThetaHKF₂₁ R R' S S' = cyclicShiftThetaHKL₉₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₁ cyclicShiftThetaHKL₉₇ cyclicShiftThetaHKSeg₅₈ cyclicShiftThetaHKSeg₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₂₁_eq_HKL₉₇_cut (R R' S S' : B) : cyclicShiftThetaHKF₂₁ R R' S S' = cyclicShiftThetaHKL₉₇ R R' S S' := by
  rw [thetaHKF₂₁_eq_HKL₉₇]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₀ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((hexR R S (S' ⊗ R')).symm) ≪⊗≫
    whiskerRightIso (α_ _ _ _ ≪≫ varTgtFirst (whiskerRightEquivCounit (assocCounit R S S') R') (pentagonator R S S' R').symm) (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₅₄` cut into segments. -/
def cyclicShiftThetaHKL₉₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₀ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₅₄_eq_HKL₉₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₅₄ R R' S S' = cyclicShiftThetaHKL₉₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₅₄ cyclicShiftThetaHKL₉₈ cyclicShiftThetaHKSeg₅₃ cyclicShiftThetaHKSeg₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₅₄_eq_HKL₉₈_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₅₄ R R' S S' = cyclicShiftThetaHKL₉₈ R R' S S' := by
  rw [thetaHKSeg₅₄_eq_HKL₉₈]

/-- `HKSeg₅₅` with `HKSeg₅₄` cut into segments. -/
def cyclicShiftThetaHKL₉₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₉₈ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₅₅_eq_HKL₉₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₅₅ R R' S S' = cyclicShiftThetaHKL₉₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₅₅ cyclicShiftThetaHKL₉₉
  rw [thetaHKSeg₅₄_eq_HKL₉₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₁ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₆₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₅₅` cut into segments. -/
def cyclicShiftThetaHKL₁₀₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₉₉_eq_HKL₁₀₀ (R R' S S' : B) : cyclicShiftThetaHKL₉₉ R R' S S' = cyclicShiftThetaHKL₁₀₀ R R' S S' := by
  unfold cyclicShiftThetaHKL₉₉ cyclicShiftThetaHKL₁₀₀ cyclicShiftThetaHKL₉₈ cyclicShiftThetaHKSeg₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₅₅_eq_HKL₁₀₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₅₅ R R' S S' = cyclicShiftThetaHKL₁₀₀ R R' S S' := by
  rw [thetaHKSeg₅₅_eq_HKL₉₉, thetaHKL₉₉_eq_HKL₁₀₀]

/-- `HKSeg₅₈` with `HKSeg₅₅` cut into segments. -/
def cyclicShiftThetaHKL₁₀₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₁₀₀ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKPair₁₀Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₅₈_eq_HKL₁₀₁ (R R' S S' : B) : cyclicShiftThetaHKSeg₅₈ R R' S S' = cyclicShiftThetaHKL₁₀₁ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₅₈ cyclicShiftThetaHKL₁₀₁
  rw [thetaHKSeg₅₅_eq_HKL₁₀₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₂ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S S') R').symm) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₄₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₅₁` cut into segments. -/
def cyclicShiftThetaHKL₁₀₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHKSeg₆₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₅₁_eq_HKL₁₀₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₅₁ R R' S S' = cyclicShiftThetaHKL₁₀₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₅₁ cyclicShiftThetaHKL₁₀₂ cyclicShiftThetaHKSeg₃₉ cyclicShiftThetaHKSeg₆₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₅₁_eq_HKL₁₀₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₅₁ R R' S S' = cyclicShiftThetaHKL₁₀₂ R R' S S' := by
  rw [thetaHKSeg₅₁_eq_HKL₁₀₂]

/-- `HKPair₁₀Y` with `HKSeg₅₁` cut into segments. -/
def cyclicShiftThetaHKL₁₀₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKL₁₀₂ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKPair₁₀Y_eq_HKL₁₀₃ (R R' S S' : B) : cyclicShiftThetaHKPair₁₀Y R R' S S' = cyclicShiftThetaHKL₁₀₃ R R' S S' := by
  unfold cyclicShiftThetaHKPair₁₀Y cyclicShiftThetaHKL₁₀₃
  rw [thetaHKSeg₅₁_eq_HKL₁₀₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₆₂ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `HKPair₁₀Y` cut into segments. -/
def cyclicShiftThetaHKL₁₀₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₆₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₀₃_eq_HKL₁₀₄ (R R' S S' : B) : cyclicShiftThetaHKL₁₀₃ R R' S S' = cyclicShiftThetaHKL₁₀₄ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₀₃ cyclicShiftThetaHKL₁₀₄ cyclicShiftThetaHKL₁₀₂ cyclicShiftThetaHKSeg₆₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₁₀Y_eq_HKL₁₀₄_cut (R R' S S' : B) : cyclicShiftThetaHKPair₁₀Y R R' S S' = cyclicShiftThetaHKL₁₀₄ R R' S S' := by
  rw [thetaHKPair₁₀Y_eq_HKL₁₀₃, thetaHKL₁₀₃_eq_HKL₁₀₄]

/-- `HKSeg₅₈` with `HKPair₁₀Y` cut into segments. -/
def cyclicShiftThetaHKL₁₀₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₁₀₀ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKL₁₀₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₀₁_eq_HKL₁₀₅ (R R' S S' : B) : cyclicShiftThetaHKL₁₀₁ R R' S S' = cyclicShiftThetaHKL₁₀₅ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₀₁ cyclicShiftThetaHKL₁₀₅
  rw [thetaHKPair₁₀Y_eq_HKL₁₀₄_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₁₁ (R R' S S' : B) := whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) _ ≪≫ whiskerLeftIso _ ((assocCounit R (S ⊗ S') R').symm)

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₁₁x (R R' S S' : B) := whiskerLeftIso _ ((assocCounit R (S ⊗ S') R').symm) ≪≫ whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) _

theorem thetaHKPair₁₁_eq (R R' S S' : B) : cyclicShiftThetaHKPair₁₁ R R' S S' = cyclicShiftThetaHKPair₁₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₂g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₁ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₃ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₀₅_eq_HKF₂₂g (R R' S S' : B) : cyclicShiftThetaHKL₁₀₅ R R' S S' = cyclicShiftThetaHKF₂₂g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₀₅ cyclicShiftThetaHKF₂₂g cyclicShiftThetaHKL₁₀₀ cyclicShiftThetaHKL₁₀₄ cyclicShiftThetaHKPair₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 11. -/
def cyclicShiftThetaHKF₂₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₁x R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₃ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₂g_eq_HKF₂₂ (R R' S S' : B) : cyclicShiftThetaHKF₂₂g R R' S S' = cyclicShiftThetaHKF₂₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₂g cyclicShiftThetaHKF₂₂
  rw [thetaHKPair₁₁_eq]

theorem thetaHKSeg₅₈_eq_HKF₂₂_d (R R' S S' : B) : cyclicShiftThetaHKSeg₅₈ R R' S S' = cyclicShiftThetaHKF₂₂ R R' S S' := by
  rw [thetaHKSeg₅₈_eq_HKL₁₀₁, thetaHKL₁₀₁_eq_HKL₁₀₅, thetaHKL₁₀₅_eq_HKF₂₂g, thetaHKF₂₂g_eq_HKF₂₂]

/-- `HKL₉₇` with `HKSeg₅₈` replaced by `HKF₂₂`. -/
def cyclicShiftThetaHKD₄₀ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₂₂ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₉₇_eq_HKD₄₀ (R R' S S' : B) : cyclicShiftThetaHKL₉₇ R R' S S' = cyclicShiftThetaHKD₄₀ R R' S S' := by
  unfold cyclicShiftThetaHKL₉₇ cyclicShiftThetaHKD₄₀
  rw [thetaHKSeg₅₈_eq_HKF₂₂_d]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₃g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (λ_ (assoc R (S ⊗ S') R') ≪≫ (ρ_ (assoc R (S ⊗ S') R')).symm ≪≫ whiskerLeftIso (assoc R (S ⊗ S') R') ((assocCounit R (S ⊗ S') R').symm) ≪≫ (α_ (assoc R (S ⊗ S') R') (assocInv R (S ⊗ S') R') (assoc R (S ⊗ S') R')).symm) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₃ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₂₂_eq_HKF₂₃g (R R' S S' : B) : cyclicShiftThetaHKF₂₂ R R' S S' = cyclicShiftThetaHKF₂₃g R R' S S' := by
  unfold cyclicShiftThetaHKF₂₂ cyclicShiftThetaHKF₂₃g cyclicShiftThetaHKPair₁₁x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 12. -/
def cyclicShiftThetaHKF₂₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightIso (assocUnit R (S ⊗ S') R') (assoc R (S ⊗ S') R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₃ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₃g_eq_HKF₂₃ (R R' S S' : B) : cyclicShiftThetaHKF₂₃g R R' S S' = cyclicShiftThetaHKF₂₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₃g cyclicShiftThetaHKF₂₃
  rw [show λ_ (assoc R (S ⊗ S') R') ≪≫ (ρ_ (assoc R (S ⊗ S') R')).symm ≪≫ whiskerLeftIso (assoc R (S ⊗ S') R') ((assocCounit R (S ⊗ S') R').symm) ≪≫ (α_ (assoc R (S ⊗ S') R') (assocInv R (S ⊗ S') R') (assoc R (S ⊗ S') R')).symm = whiskerRightIso (assocUnit R (S ⊗ S') R') (assoc R (S ⊗ S') R') from (whiskerRightIso_unit_eq_of_triangle (assocUnit R (S ⊗ S') R') (assocCounit R (S ⊗ S') R') (assocUnit_assocCounit_left R (S ⊗ S') R')).symm]

theorem thetaHKF₂₂_eq_HKF₂₃_d (R R' S S' : B) : cyclicShiftThetaHKF₂₂ R R' S S' = cyclicShiftThetaHKF₂₃ R R' S S' := by
  rw [thetaHKF₂₂_eq_HKF₂₃g, thetaHKF₂₃g_eq_HKF₂₃]

/-- `HKD₄₀` with `HKF₂₂` replaced by `HKF₂₃`. -/
def cyclicShiftThetaHKD₄₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₂₃ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₄₀_eq_HKD₄₁ (R R' S S' : B) : cyclicShiftThetaHKD₄₀ R R' S S' = cyclicShiftThetaHKD₄₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₄₀ cyclicShiftThetaHKD₄₁
  rw [thetaHKF₂₂_eq_HKF₂₃_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₄₉ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₆₃` cut into segments. -/
def cyclicShiftThetaHKL₁₀₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S S') R').symm) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₆₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₆₃_eq_HKL₁₀₆ (R R' S S' : B) : cyclicShiftThetaHKSeg₆₃ R R' S S' = cyclicShiftThetaHKL₁₀₆ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₆₃ cyclicShiftThetaHKL₁₀₆ cyclicShiftThetaHKSeg₆₂ cyclicShiftThetaHKSeg₆₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₆₃_eq_HKL₁₀₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₆₃ R R' S S' = cyclicShiftThetaHKL₁₀₆ R R' S S' := by
  rw [thetaHKSeg₆₃_eq_HKL₁₀₆]

/-- `HKF₂₃` with `HKSeg₆₃` cut into segments. -/
def cyclicShiftThetaHKL₁₀₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightIso (assocUnit R (S ⊗ S') R') (assoc R (S ⊗ S') R')) ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKL₁₀₆ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₃_eq_HKL₁₀₇ (R R' S S' : B) : cyclicShiftThetaHKF₂₃ R R' S S' = cyclicShiftThetaHKL₁₀₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₃ cyclicShiftThetaHKL₁₀₇
  rw [thetaHKSeg₆₃_eq_HKL₁₀₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₁₂X (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (assocUnit R (S ⊗ S') R') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₁₂ (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerRightEquivCounit (assocCounit R S S') R').symm)

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₁₂x (R R' S S' : B) := whiskerLeftIso _ ((whiskerRightEquivCounit (assocCounit R S S') R').symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') _

theorem thetaHKPair₁₂_eq (R R' S S' : B) : cyclicShiftThetaHKPair₁₂ R R' S S' = cyclicShiftThetaHKPair₁₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₄g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂ R R' S S') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₀₇_eq_HKF₂₄g (R R' S S' : B) : cyclicShiftThetaHKL₁₀₇ R R' S S' = cyclicShiftThetaHKF₂₄g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₀₇ cyclicShiftThetaHKF₂₄g cyclicShiftThetaHKL₁₀₆ cyclicShiftThetaHKPair₁₂ cyclicShiftThetaHKPair₁₂X
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 12. -/
def cyclicShiftThetaHKF₂₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂x R R' S S') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₄g_eq_HKF₂₄ (R R' S S' : B) : cyclicShiftThetaHKF₂₄g R R' S S' = cyclicShiftThetaHKF₂₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₄g cyclicShiftThetaHKF₂₄
  rw [thetaHKPair₁₂_eq]

theorem thetaHKF₂₃_eq_HKF₂₄_d (R R' S S' : B) : cyclicShiftThetaHKF₂₃ R R' S S' = cyclicShiftThetaHKF₂₄ R R' S S' := by
  rw [thetaHKF₂₃_eq_HKL₁₀₇, thetaHKL₁₀₇_eq_HKF₂₄g, thetaHKF₂₄g_eq_HKF₂₄]

/-- `HKD₄₁` with `HKF₂₃` replaced by `HKF₂₄`. -/
def cyclicShiftThetaHKD₄₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₂₄ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₄₁_eq_HKD₄₂ (R R' S S' : B) : cyclicShiftThetaHKD₄₁ R R' S S' = cyclicShiftThetaHKD₄₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₄₁ cyclicShiftThetaHKD₄₂
  rw [thetaHKF₂₃_eq_HKF₂₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₅ (R R' S S' : B) :
    assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') ((hexR R S (S' ⊗ R')).symm) ≪⊗≫
    whiskerRightIso ((pentagonator R S S' R').symm) (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKSeg₆₀` cut into segments. -/
def cyclicShiftThetaHKL₁₀₈ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₅ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₆₀_eq_HKL₁₀₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₆₀ R R' S S' = cyclicShiftThetaHKL₁₀₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₆₀ cyclicShiftThetaHKL₁₀₈ varTgtFirst cyclicShiftThetaHKSeg₆₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₆₀_eq_HKL₁₀₈_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₆₀ R R' S S' = cyclicShiftThetaHKL₁₀₈ R R' S S' := by
  rw [thetaHKSeg₆₀_eq_HKL₁₀₈]

/-- `HKSeg₆₁` with `HKSeg₆₀` cut into segments. -/
def cyclicShiftThetaHKL₁₀₉ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₀₈ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₆₁_eq_HKL₁₀₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₆₁ R R' S S' = cyclicShiftThetaHKL₁₀₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₆₁ cyclicShiftThetaHKL₁₀₉
  rw [thetaHKSeg₆₀_eq_HKL₁₀₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₆ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₆₅ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₆₁` cut into segments. -/
def cyclicShiftThetaHKL₁₁₀ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₆ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₀₉_eq_HKL₁₁₀ (R R' S S' : B) : cyclicShiftThetaHKL₁₀₉ R R' S S' = cyclicShiftThetaHKL₁₁₀ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₀₉ cyclicShiftThetaHKL₁₁₀ cyclicShiftThetaHKL₁₀₈ cyclicShiftThetaHKSeg₆₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₆₁_eq_HKL₁₁₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₆₁ R R' S S' = cyclicShiftThetaHKL₁₁₀ R R' S S' := by
  rw [thetaHKSeg₆₁_eq_HKL₁₀₉, thetaHKL₁₀₉_eq_HKL₁₁₀]

/-- `HKF₂₄` with `HKSeg₆₁` cut into segments. -/
def cyclicShiftThetaHKL₁₁₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₁₁₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂x R R' S S') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₄_eq_HKL₁₁₁ (R R' S S' : B) : cyclicShiftThetaHKF₂₄ R R' S S' = cyclicShiftThetaHKL₁₁₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₄ cyclicShiftThetaHKL₁₁₁
  rw [thetaHKSeg₆₁_eq_HKL₁₁₀_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₁₀ (R R' S S' : B) := (whiskerRightEquivCounit (assocCounit R S S') R') ≪≫ ((whiskerRightEquivCounit (assocCounit R S S') R').symm)

theorem thetaHKPairC₁₀_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₁₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₅g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPairC₁₀ R R' S S') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₁₁_eq_HKF₂₅g (R R' S S' : B) : cyclicShiftThetaHKL₁₁₁ R R' S S' = cyclicShiftThetaHKF₂₅g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₁₁ cyclicShiftThetaHKF₂₅g cyclicShiftThetaHKL₁₁₀ cyclicShiftThetaHKPair₁₂x cyclicShiftThetaHKPairC₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 12. -/
def cyclicShiftThetaHKF₂₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R'))) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₅g_eq_HKF₂₅ (R R' S S' : B) : cyclicShiftThetaHKF₂₅g R R' S S' = cyclicShiftThetaHKF₂₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₅g cyclicShiftThetaHKF₂₅
  rw [thetaHKPairC₁₀_eq]

theorem thetaHKF₂₄_eq_HKF₂₅_d (R R' S S' : B) : cyclicShiftThetaHKF₂₄ R R' S S' = cyclicShiftThetaHKF₂₅ R R' S S' := by
  rw [thetaHKF₂₄_eq_HKL₁₁₁, thetaHKL₁₁₁_eq_HKF₂₅g, thetaHKF₂₅g_eq_HKF₂₅]

/-- `HKD₄₂` with `HKF₂₄` replaced by `HKF₂₅`. -/
def cyclicShiftThetaHKD₄₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₂₅ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₄₂_eq_HKD₄₃ (R R' S S' : B) : cyclicShiftThetaHKD₄₂ R R' S S' = cyclicShiftThetaHKD₄₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₄₂ cyclicShiftThetaHKD₄₃
  rw [thetaHKF₂₄_eq_HKF₂₅_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₇ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₁₆ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso ((hexR R S (S' ⊗ R')).symm) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₆₆` cut into segments. -/
def cyclicShiftThetaHKL₁₁₂ (R R' S S' : B) :
    ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₆₇ R R' S S' ≪⊗≫
    whiskerRightIso ((pentagonator R S S' R').symm) (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₆₆_eq_HKL₁₁₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₆₆ R R' S S' = cyclicShiftThetaHKL₁₁₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₆₆ cyclicShiftThetaHKL₁₁₂ cyclicShiftThetaHKSeg₆₅ cyclicShiftThetaHKSeg₆₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₆₆_eq_HKL₁₁₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₆₆ R R' S S' = cyclicShiftThetaHKL₁₁₂ R R' S S' := by
  rw [thetaHKSeg₆₆_eq_HKL₁₁₂]

/-- `HKF₂₅` with `HKSeg₆₆` cut into segments. -/
def cyclicShiftThetaHKL₁₁₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKL₁₁₂ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R'))) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₅_eq_HKL₁₁₃ (R R' S S' : B) : cyclicShiftThetaHKF₂₅ R R' S S' = cyclicShiftThetaHKL₁₁₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₅ cyclicShiftThetaHKL₁₁₃
  rw [thetaHKSeg₆₆_eq_HKL₁₁₂_cut]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₁₃ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) ((pentagonator R S S' R').symm)) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₁₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) ((pentagonator R S S' R').symm))

theorem thetaHKPair₁₃_eq (R R' S S' : B) : cyclicShiftThetaHKPair₁₃ R R' S S' = cyclicShiftThetaHKPair₁₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 13 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₆g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₃ R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₁₃_eq_HKF₂₆g (R R' S S' : B) : cyclicShiftThetaHKL₁₁₃ R R' S S' = cyclicShiftThetaHKF₂₆g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₁₃ cyclicShiftThetaHKF₂₆g cyclicShiftThetaHKL₁₁₂ cyclicShiftThetaHKPair₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 13. -/
def cyclicShiftThetaHKF₂₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₃x R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₆₄ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₆g_eq_HKF₂₆ (R R' S S' : B) : cyclicShiftThetaHKF₂₆g R R' S S' = cyclicShiftThetaHKF₂₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₆g cyclicShiftThetaHKF₂₆
  rw [thetaHKPair₁₃_eq]

theorem thetaHKF₂₅_eq_HKF₂₆_d (R R' S S' : B) : cyclicShiftThetaHKF₂₅ R R' S S' = cyclicShiftThetaHKF₂₆ R R' S S' := by
  rw [thetaHKF₂₅_eq_HKL₁₁₃, thetaHKL₁₁₃_eq_HKF₂₆g, thetaHKF₂₆g_eq_HKF₂₆]

/-- `HKD₄₃` with `HKF₂₅` replaced by `HKF₂₆`. -/
def cyclicShiftThetaHKD₄₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₂₆ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₄₃_eq_HKD₄₄ (R R' S S' : B) : cyclicShiftThetaHKD₄₃ R R' S S' = cyclicShiftThetaHKD₄₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₄₃ cyclicShiftThetaHKD₄₄
  rw [thetaHKF₂₅_eq_HKF₂₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₈ (R R' S S' : B) :
    assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) S' R') (whiskerRightIso (hexR R S (S' ⊗ R')) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso ((assocNat (braid R S) (𝟙 S') (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S) S' R') (tensorIdRight (braid R S) S' R')).symm) (assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S R S' R').symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (tensorLeftIso₃₃ S (hexR R S' R')) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S) (braid R S') (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerRightIso ((tensorRightIso₃₃ (hexR R S S') R').symm) (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S S' R R') ((𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ (braid R (S ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso ((whiskerRightIso (tensorIdLeft S S' (braid R R')).symm (assoc S S' (R' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 S') (braid R R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso ((hexR R (S ⊗ S') R').symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R')) (whiskerRightIso ((pentagonator S S' R' R).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) ((assocUnit S (S' ⊗ R') R).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₂₈` cut into segments. -/
def cyclicShiftThetaHKL₁₁₄ (R R' S S' : B) :
    (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≅
      (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ braid R ((S ⊗ S') ⊗ R') ≫ (assoc S S' R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonator R S S' R') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    cyclicShiftThetaHKSeg₆₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₂₈_eq_HKL₁₁₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₂₈ R R' S S' = cyclicShiftThetaHKL₁₁₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₂₈ cyclicShiftThetaHKL₁₁₄ slideAssocHexR cyclicShiftThetaHKSeg₆₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₂₈_eq_HKL₁₁₄_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₂₈ R R' S S' = cyclicShiftThetaHKL₁₁₄ R R' S S' := by
  rw [thetaHKSeg₂₈_eq_HKL₁₁₄]

/-- `HKSeg₄₉` with `HKSeg₂₈` cut into segments. -/
def cyclicShiftThetaHKL₁₁₅ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKL₁₁₄ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₄₉_eq_HKL₁₁₅ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₉ R R' S S' = cyclicShiftThetaHKL₁₁₅ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₉ cyclicShiftThetaHKL₁₁₅
  rw [thetaHKSeg₂₈_eq_HKL₁₁₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₆₉ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₆₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₇ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₉` cut into segments. -/
def cyclicShiftThetaHKL₁₁₆ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S S' R') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₆₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₁₅_eq_HKL₁₁₆ (R R' S S' : B) : cyclicShiftThetaHKL₁₁₅ R R' S S' = cyclicShiftThetaHKL₁₁₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₁₅ cyclicShiftThetaHKL₁₁₆ cyclicShiftThetaHKL₁₁₄ cyclicShiftThetaHKSeg₆₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₉_eq_HKL₁₁₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₉ R R' S S' = cyclicShiftThetaHKL₁₁₆ R R' S S' := by
  rw [thetaHKSeg₄₉_eq_HKL₁₁₅, thetaHKL₁₁₅_eq_HKL₁₁₆]

/-- `HKSeg₆₄` with `HKSeg₄₉` cut into segments. -/
def cyclicShiftThetaHKL₁₁₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKL₁₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₆₄_eq_HKL₁₁₇ (R R' S S' : B) : cyclicShiftThetaHKSeg₆₄ R R' S S' = cyclicShiftThetaHKL₁₁₇ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₆₄ cyclicShiftThetaHKL₁₁₇
  rw [thetaHKSeg₄₉_eq_HKL₁₁₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₇₀ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKSeg₆₉ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₆₄` cut into segments. -/
def cyclicShiftThetaHKL₁₁₈ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator R S S' R') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₇₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₁₇_eq_HKL₁₁₈ (R R' S S' : B) : cyclicShiftThetaHKL₁₁₇ R R' S S' = cyclicShiftThetaHKL₁₁₈ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₁₇ cyclicShiftThetaHKL₁₁₈ cyclicShiftThetaHKL₁₁₆ cyclicShiftThetaHKSeg₇₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₆₄_eq_HKL₁₁₈_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₆₄ R R' S S' = cyclicShiftThetaHKL₁₁₈ R R' S S' := by
  rw [thetaHKSeg₆₄_eq_HKL₁₁₇, thetaHKL₁₁₇_eq_HKL₁₁₈]

/-- `HKF₂₆` with `HKSeg₆₄` cut into segments. -/
def cyclicShiftThetaHKL₁₁₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₃x R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKL₁₁₈ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₆_eq_HKL₁₁₉ (R R' S S' : B) : cyclicShiftThetaHKF₂₆ R R' S S' = cyclicShiftThetaHKL₁₁₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₆ cyclicShiftThetaHKL₁₁₉
  rw [thetaHKSeg₆₄_eq_HKL₁₁₈_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₁₁ (R R' S S' : B) := ((pentagonator R S S' R').symm) ≪≫ (pentagonator R S S' R')

theorem thetaHKPairC₁₁_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₁₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 13 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₂₇g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPairC₁₁ R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₇₀ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₁₉_eq_HKF₂₇g (R R' S S' : B) : cyclicShiftThetaHKL₁₁₉ R R' S S' = cyclicShiftThetaHKF₂₇g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₁₉ cyclicShiftThetaHKF₂₇g cyclicShiftThetaHKPair₁₃x cyclicShiftThetaHKL₁₁₈ cyclicShiftThetaHKPairC₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 13. -/
def cyclicShiftThetaHKF₂₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₆₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₁₂X R R' S S') ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R'))) (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₇₀ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₂₇g_eq_HKF₂₇ (R R' S S' : B) : cyclicShiftThetaHKF₂₇g R R' S S' = cyclicShiftThetaHKF₂₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₂₇g cyclicShiftThetaHKF₂₇
  rw [thetaHKPairC₁₁_eq]

theorem thetaHKF₂₆_eq_HKF₂₇_d (R R' S S' : B) : cyclicShiftThetaHKF₂₆ R R' S S' = cyclicShiftThetaHKF₂₇ R R' S S' := by
  rw [thetaHKF₂₆_eq_HKL₁₁₉, thetaHKL₁₁₉_eq_HKF₂₇g, thetaHKF₂₇g_eq_HKF₂₇]

/-- `HKD₄₄` with `HKF₂₆` replaced by `HKF₂₇`. -/
def cyclicShiftThetaHKD₄₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKF₂₇ R R' S S') (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₉ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKF₁₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₄₄_eq_HKD₄₅ (R R' S S' : B) : cyclicShiftThetaHKD₄₄ R R' S S' = cyclicShiftThetaHKD₄₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₄₄ cyclicShiftThetaHKD₄₅
  rw [thetaHKF₂₆_eq_HKF₂₇_d]

end BraidedMonoidalBicategory
end Cattrace
