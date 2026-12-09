import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26c

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 4 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 6: cancel (whiskerLeftEquivUnit S' (assocUnit S R' R)).symm with step 71 (right, 1 runs)
* reduction step 7: slide (whiskerLeftEquivCounit R (assocCounit S S' R')).symm before, then cancel; cancel whiskerLeftEquivUnit R (assocUnit S S' R') with step 65 (right, 1 runs)
* reduction step 8: slide assocUnit (S' ⊗ S) R' R after, then cancel; cancel (assocCounit (S' ⊗ S) R' R).symm with step 75 (right, 1 runs)

Continued in Region6fT26e.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₃₂_eq_HKL₅₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₂ R R' S S' = cyclicShiftThetaHKL₅₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₂ cyclicShiftThetaHKL₅₂ cyclicShiftThetaHKSeg₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₂_eq_HKL₅₂_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₂ R R' S S' = cyclicShiftThetaHKL₅₂ R R' S S' := by
  rw [thetaHKSeg₃₂_eq_HKL₅₂]

/-- `HKSeg₃₄` with `HKSeg₃₂` cut into segments. -/
def cyclicShiftThetaHKL₅₃ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKL₅₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₃₄_eq_HKL₅₃ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₄ R R' S S' = cyclicShiftThetaHKL₅₃ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₄ cyclicShiftThetaHKL₅₃
  rw [thetaHKSeg₃₂_eq_HKL₅₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₇ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₂₈ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKPair₄Y R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R ≫ (assoc S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₃₆ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₄` cut into segments. -/
def cyclicShiftThetaHKL₅₄ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₅₃_eq_HKL₅₄ (R R' S S' : B) : cyclicShiftThetaHKL₅₃ R R' S S' = cyclicShiftThetaHKL₅₄ R R' S S' := by
  unfold cyclicShiftThetaHKL₅₃ cyclicShiftThetaHKL₅₄ cyclicShiftThetaHKL₅₂ cyclicShiftThetaHKSeg₃₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₄_eq_HKL₅₄_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₄ R R' S S' = cyclicShiftThetaHKL₅₄ R R' S S' := by
  rw [thetaHKSeg₃₄_eq_HKL₅₃, thetaHKL₅₃_eq_HKL₅₄]

/-- `HKSeg₃₅` with `HKSeg₃₄` cut into segments. -/
def cyclicShiftThetaHKL₅₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKL₅₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₅Y R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₃₅_eq_HKL₅₅ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₅ R R' S S' = cyclicShiftThetaHKL₅₅ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₅ cyclicShiftThetaHKL₅₅
  rw [thetaHKSeg₃₄_eq_HKL₅₄_cut]

/-- `HKSeg₃₅` cut into segments. -/
def cyclicShiftThetaHKL₅₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₅Y R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₅₅_eq_HKL₅₆ (R R' S S' : B) : cyclicShiftThetaHKL₅₅ R R' S S' = cyclicShiftThetaHKL₅₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₅₅ cyclicShiftThetaHKL₅₆ cyclicShiftThetaHKL₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₅_eq_HKL₅₆_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₅ R R' S S' = cyclicShiftThetaHKL₅₆ R R' S S' := by
  rw [thetaHKSeg₃₅_eq_HKL₅₅, thetaHKL₅₅_eq_HKL₅₆]

/-- `HKF₁₀` with `HKSeg₃₅` cut into segments. -/
def cyclicShiftThetaHKL₅₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (cyclicShiftThetaHKL₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ braid R (S' ⊗ (S ⊗ R'))) (Iso.refl (assoc S' (S ⊗ R') R ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso (hexR R S' (S ⊗ R')) (assocInv S' (S ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₀_eq_HKL₅₇ (R R' S S' : B) : cyclicShiftThetaHKF₁₀ R R' S S' = cyclicShiftThetaHKL₅₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₀ cyclicShiftThetaHKL₅₇
  rw [thetaHKSeg₃₅_eq_HKL₅₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₆Y (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPair₅Y R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    hexR R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₆ (R R' S S' : B) := whiskerLeftIso _ ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₆Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₆Y R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm)

theorem thetaHKPair₆_eq (R R' S S' : B) : cyclicShiftThetaHKPair₆ R R' S S' = cyclicShiftThetaHKPair₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₁g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₆ R R' S S') (assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₅₇_eq_HKF₁₁g (R R' S S' : B) : cyclicShiftThetaHKL₅₇ R R' S S' = cyclicShiftThetaHKF₁₁g R R' S S' := by
  unfold cyclicShiftThetaHKL₅₇ cyclicShiftThetaHKF₁₁g cyclicShiftThetaHKL₅₆ cyclicShiftThetaHKPair₆ cyclicShiftThetaHKPair₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 6. -/
def cyclicShiftThetaHKF₁₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₆x R R' S S') (assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₁g_eq_HKF₁₁ (R R' S S' : B) : cyclicShiftThetaHKF₁₁g R R' S S' = cyclicShiftThetaHKF₁₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₁g cyclicShiftThetaHKF₁₁
  rw [thetaHKPair₆_eq]

theorem thetaHKF₁₀_eq_HKF₁₁_d (R R' S S' : B) : cyclicShiftThetaHKF₁₀ R R' S S' = cyclicShiftThetaHKF₁₁ R R' S S' := by
  rw [thetaHKF₁₀_eq_HKL₅₇, thetaHKL₅₇_eq_HKF₁₁g, thetaHKF₁₁g_eq_HKF₁₁]

/-- `HKD₂₈` with `HKF₁₀` replaced by `HKF₁₁`. -/
def cyclicShiftThetaHKD₃₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₈_eq_HKD₃₀ (R R' S S' : B) : cyclicShiftThetaHKD₂₈ R R' S S' = cyclicShiftThetaHKD₃₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₈ cyclicShiftThetaHKD₃₀
  rw [thetaHKF₁₀_eq_HKF₁₁_d]

/-- `HKD₂₉` with `HKD₂₈` replaced by `HKD₃₀`. -/
def cyclicShiftThetaHKD₃₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₃₀ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₂₉_eq_HKD₃₁ (R R' S S' : B) : cyclicShiftThetaHKD₂₉ R R' S S' = cyclicShiftThetaHKD₃₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₂₉ cyclicShiftThetaHKD₃₁
  rw [thetaHKD₂₈_eq_HKD₃₀]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₆Y R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKF₁₁` cut into segments. -/
def cyclicShiftThetaHKL₅₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₁₁_eq_HKL₅₈ (R R' S S' : B) : cyclicShiftThetaHKF₁₁ R R' S S' = cyclicShiftThetaHKL₅₈ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₁ cyclicShiftThetaHKL₅₈ cyclicShiftThetaHKPair₆x cyclicShiftThetaHKSeg₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₁₁_eq_HKL₅₈_cut (R R' S S' : B) : cyclicShiftThetaHKF₁₁ R R' S S' = cyclicShiftThetaHKL₅₈ R R' S S' := by
  rw [thetaHKF₁₁_eq_HKL₅₈]

/-- `HKD₃₀` with `HKF₁₁` cut into segments. -/
def cyclicShiftThetaHKL₅₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₅₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₀_eq_HKL₅₉ (R R' S S' : B) : cyclicShiftThetaHKD₃₀ R R' S S' = cyclicShiftThetaHKL₅₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₀ cyclicShiftThetaHKL₅₉
  rw [thetaHKF₁₁_eq_HKL₅₈_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₆ (R R' S S' : B) := ((whiskerLeftEquivUnit S' (assocUnit S R' R)).symm) ≪≫ (whiskerLeftEquivUnit S' (assocUnit S R' R))

theorem thetaHKPairC₆_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₂g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (cyclicShiftThetaHKPairC₆ R R' S S') (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₅₉_eq_HKF₁₂g (R R' S S' : B) : cyclicShiftThetaHKL₅₉ R R' S S' = cyclicShiftThetaHKF₁₂g R R' S S' := by
  unfold cyclicShiftThetaHKL₅₉ cyclicShiftThetaHKF₁₂g cyclicShiftThetaHKL₅₈ cyclicShiftThetaHKPairC₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 6. -/
def cyclicShiftThetaHKF₁₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (Iso.refl ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R))) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₂g_eq_HKF₁₂ (R R' S S' : B) : cyclicShiftThetaHKF₁₂g R R' S S' = cyclicShiftThetaHKF₁₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₂g cyclicShiftThetaHKF₁₂
  rw [thetaHKPairC₆_eq]

theorem thetaHKD₃₀_eq_HKF₁₂_d (R R' S S' : B) : cyclicShiftThetaHKD₃₀ R R' S S' = cyclicShiftThetaHKF₁₂ R R' S S' := by
  rw [thetaHKD₃₀_eq_HKL₅₉, thetaHKL₅₉_eq_HKF₁₂g, thetaHKF₁₂g_eq_HKF₁₂]

/-- `HKD₃₁` with `HKD₃₀` replaced by `HKF₁₂`. -/
def cyclicShiftThetaHKD₃₂ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₁₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₁_eq_HKD₃₂ (R R' S S' : B) : cyclicShiftThetaHKD₃₁ R R' S S' = cyclicShiftThetaHKD₃₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₁ cyclicShiftThetaHKD₃₂
  rw [thetaHKD₃₀_eq_HKF₁₂_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₃₉ (R R' S S' : B) :
    𝟙 (R ⊗ ((S ⊗ S') ⊗ R')) ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' :=
  Iso.refl _ ≪⊗≫
    (assocCounit R (S ⊗ S') R').symm ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S S') R').symm) (assoc R (S ⊗ S') R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₆` cut into segments. -/
def cyclicShiftThetaHKL₆₀ (R R' S S' : B) :
    𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) ≅
      (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftEquivCounit R (assocCounit S S' R')).symm ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₆_eq_HKL₆₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₆ R R' S S' = cyclicShiftThetaHKL₆₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₆ cyclicShiftThetaHKL₆₀ cyclicShiftThetaHKSeg₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₆_eq_HKL₆₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₆ R R' S S' = cyclicShiftThetaHKL₆₀ R R' S S' := by
  rw [thetaHKSeg₆_eq_HKL₆₀]

/-- `HKPair₁Y` with `HKSeg₆` cut into segments. -/
def cyclicShiftThetaHKL₆₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₃₂Y R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaHKL₆₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKPair₁Y_eq_HKL₆₁ (R R' S S' : B) : cyclicShiftThetaHKPair₁Y R R' S S' = cyclicShiftThetaHKL₆₁ R R' S S' := by
  unfold cyclicShiftThetaHKPair₁Y cyclicShiftThetaHKL₆₁
  rw [thetaHKSeg₆_eq_HKL₆₀_cut]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₃g (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₃₂Y R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (λ_ ((𝟙 R ⊗ₘ assoc S S' R')) ≪≫ (ρ_ ((𝟙 R ⊗ₘ assoc S S' R'))).symm ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc S S' R')) ((whiskerLeftEquivCounit R (assocCounit S S' R')).symm) ≪≫ (α_ ((𝟙 R ⊗ₘ assoc S S' R')) ((𝟙 R ⊗ₘ assocInv S S' R')) ((𝟙 R ⊗ₘ assoc S S' R'))).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₆₁_eq_HKF₁₃g (R R' S S' : B) : cyclicShiftThetaHKL₆₁ R R' S S' = cyclicShiftThetaHKF₁₃g R R' S S' := by
  unfold cyclicShiftThetaHKL₆₁ cyclicShiftThetaHKF₁₃g cyclicShiftThetaHKL₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 7. -/
def cyclicShiftThetaHKF₁₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHJPair₃₂Y R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S S' R')) ((𝟙 R ⊗ₘ assoc S S' R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₃g_eq_HKF₁₃ (R R' S S' : B) : cyclicShiftThetaHKF₁₃g R R' S S' = cyclicShiftThetaHKF₁₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₃g cyclicShiftThetaHKF₁₃
  rw [show λ_ ((𝟙 R ⊗ₘ assoc S S' R')) ≪≫ (ρ_ ((𝟙 R ⊗ₘ assoc S S' R'))).symm ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assoc S S' R')) ((whiskerLeftEquivCounit R (assocCounit S S' R')).symm) ≪≫ (α_ ((𝟙 R ⊗ₘ assoc S S' R')) ((𝟙 R ⊗ₘ assocInv S S' R')) ((𝟙 R ⊗ₘ assoc S S' R'))).symm = whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S S' R')) ((𝟙 R ⊗ₘ assoc S S' R')) from (whiskerRightIso_unit_eq_of_triangle (whiskerLeftEquivUnit R (assocUnit S S' R')) (whiskerLeftEquivCounit R (assocCounit S S' R')) (whiskerLeftEquiv_assocUnit_assocCounit_left R S S' R')).symm]

theorem thetaHKPair₁Y_eq_HKF₁₃_d (R R' S S' : B) : cyclicShiftThetaHKPair₁Y R R' S S' = cyclicShiftThetaHKF₁₃ R R' S S' := by
  rw [thetaHKPair₁Y_eq_HKL₆₁, thetaHKL₆₁_eq_HKF₁₃g, thetaHKF₁₃g_eq_HKF₁₃]

/-- `HKPair₂Y` with `HKPair₁Y` replaced by `HKF₁₃`. -/
def cyclicShiftThetaHKD₃₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((hexR R S (S' ⊗ R')).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₁₃ R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKPair₂Y_eq_HKD₃₃ (R R' S S' : B) : cyclicShiftThetaHKPair₂Y R R' S S' = cyclicShiftThetaHKD₃₃ R R' S S' := by
  unfold cyclicShiftThetaHKPair₂Y cyclicShiftThetaHKD₃₃
  rw [thetaHKPair₁Y_eq_HKF₁₃_d]

/-- `HKSeg₁₇` with `HKPair₂Y` replaced by `HKD₃₃`. -/
def cyclicShiftThetaHKD₃₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₃₃ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₁₇_eq_HKD₃₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₁₇ R R' S S' = cyclicShiftThetaHKD₃₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₁₇ cyclicShiftThetaHKD₃₄
  rw [thetaHKPair₂Y_eq_HKD₃₃]

/-- `HKD₃₂` with `HKSeg₁₇` replaced by `HKD₃₄`. -/
def cyclicShiftThetaHKD₃₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₃₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₁₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₂_eq_HKD₃₅ (R R' S S' : B) : cyclicShiftThetaHKD₃₂ R R' S S' = cyclicShiftThetaHKD₃₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₂ cyclicShiftThetaHKD₃₅
  rw [thetaHKSeg₁₇_eq_HKD₃₄]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((hexR R S (S' ⊗ R')).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHJPair₃₂Y R R' S S') (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `HKD₃₃` cut into segments. -/
def cyclicShiftThetaHKL₆₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₄₀ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S S' R')) ((𝟙 R ⊗ₘ assoc S S' R'))) (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKD₃₃_eq_HKL₆₂ (R R' S S' : B) : cyclicShiftThetaHKD₃₃ R R' S S' = cyclicShiftThetaHKL₆₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₃ cyclicShiftThetaHKL₆₂ cyclicShiftThetaHKF₁₃ cyclicShiftThetaHKSeg₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKD₃₃_eq_HKL₆₂_cut (R R' S S' : B) : cyclicShiftThetaHKD₃₃ R R' S S' = cyclicShiftThetaHKL₆₂ R R' S S' := by
  rw [thetaHKD₃₃_eq_HKL₆₂]

/-- `HKD₃₄` with `HKD₃₃` cut into segments. -/
def cyclicShiftThetaHKL₆₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₆₂ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₄_eq_HKL₆₃ (R R' S S' : B) : cyclicShiftThetaHKD₃₄ R R' S S' = cyclicShiftThetaHKL₆₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₄ cyclicShiftThetaHKL₆₃
  rw [thetaHKD₃₃_eq_HKL₆₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

/-- `HKD₃₄` cut into segments. -/
def cyclicShiftThetaHKL₆₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₄₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S S' R')) ((𝟙 R ⊗ₘ assoc S S' R'))) (braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₆₃_eq_HKL₆₄ (R R' S S' : B) : cyclicShiftThetaHKL₆₃ R R' S S' = cyclicShiftThetaHKL₆₄ R R' S S' := by
  unfold cyclicShiftThetaHKL₆₃ cyclicShiftThetaHKL₆₄ cyclicShiftThetaHKL₆₂ cyclicShiftThetaHKSeg₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKD₃₄_eq_HKL₆₄_cut (R R' S S' : B) : cyclicShiftThetaHKD₃₄ R R' S S' = cyclicShiftThetaHKL₆₄ R R' S S' := by
  rw [thetaHKD₃₄_eq_HKL₆₃, thetaHKL₆₃_eq_HKL₆₄]

/-- `HKD₃₅` with `HKD₃₄` cut into segments. -/
def cyclicShiftThetaHKL₆₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₆₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKF₁₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKD₃₅_eq_HKL₆₅ (R R' S S' : B) : cyclicShiftThetaHKD₃₅ R R' S S' = cyclicShiftThetaHKL₆₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₃₅ cyclicShiftThetaHKL₆₅
  rw [thetaHKD₃₄_eq_HKL₆₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    cyclicShiftThetaHJSeg₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKPair₅Y` cut into segments. -/
def cyclicShiftThetaHKL₆₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅
      𝟙 (R ⊗ (S' ⊗ (S ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R'))) ≪⊗≫
    cyclicShiftThetaHKSeg₄₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPair₅Y_eq_HKL₆₆ (R R' S S' : B) : cyclicShiftThetaHKPair₅Y R R' S S' = cyclicShiftThetaHKL₆₆ R R' S S' := by
  unfold cyclicShiftThetaHKPair₅Y cyclicShiftThetaHKL₆₆ cyclicShiftThetaHKSeg₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₅Y_eq_HKL₆₆_cut (R R' S S' : B) : cyclicShiftThetaHKPair₅Y R R' S S' = cyclicShiftThetaHKL₆₆ R R' S S' := by
  rw [thetaHKPair₅Y_eq_HKL₆₆]

/-- `HKPair₆Y` with `HKPair₅Y` cut into segments. -/
def cyclicShiftThetaHKL₆₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKL₆₆ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    hexR R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem thetaHKPair₆Y_eq_HKL₆₇ (R R' S S' : B) : cyclicShiftThetaHKPair₆Y R R' S S' = cyclicShiftThetaHKL₆₇ R R' S S' := by
  unfold cyclicShiftThetaHKPair₆Y cyclicShiftThetaHKL₆₇
  rw [thetaHKPair₅Y_eq_HKL₆₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKSeg₄₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    hexR R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    Iso.refl _

/-- `HKPair₆Y` cut into segments. -/
def cyclicShiftThetaHKL₆₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₆₇_eq_HKL₆₈ (R R' S S' : B) : cyclicShiftThetaHKL₆₇ R R' S S' = cyclicShiftThetaHKL₆₈ R R' S S' := by
  unfold cyclicShiftThetaHKL₆₇ cyclicShiftThetaHKL₆₈ cyclicShiftThetaHKL₆₆ cyclicShiftThetaHKSeg₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₆Y_eq_HKL₆₈_cut (R R' S S' : B) : cyclicShiftThetaHKPair₆Y R R' S S' = cyclicShiftThetaHKL₆₈ R R' S S' := by
  rw [thetaHKPair₆Y_eq_HKL₆₇, thetaHKL₆₇_eq_HKL₆₈]

/-- `HKSeg₃₈` with `HKPair₆Y` cut into segments. -/
def cyclicShiftThetaHKL₆₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₃₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₆₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₃₈_eq_HKL₆₉ (R R' S S' : B) : cyclicShiftThetaHKSeg₃₈ R R' S S' = cyclicShiftThetaHKL₆₉ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₃₈ cyclicShiftThetaHKL₆₉
  rw [thetaHKPair₆Y_eq_HKL₆₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₄ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₃₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

/-- `HKSeg₃₈` cut into segments. -/
def cyclicShiftThetaHKL₇₀ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₄₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₃ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₆₉_eq_HKL₇₀ (R R' S S' : B) : cyclicShiftThetaHKL₆₉ R R' S S' = cyclicShiftThetaHKL₇₀ R R' S S' := by
  unfold cyclicShiftThetaHKL₆₉ cyclicShiftThetaHKL₇₀ cyclicShiftThetaHKL₆₈ cyclicShiftThetaHKSeg₄₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₃₈_eq_HKL₇₀_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₃₈ R R' S S' = cyclicShiftThetaHKL₇₀ R R' S S' := by
  rw [thetaHKSeg₃₈_eq_HKL₆₉, thetaHKL₆₉_eq_HKL₇₀]

/-- `HKF₁₂` with `HKSeg₃₈` cut into segments. -/
def cyclicShiftThetaHKL₇₁ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKL₇₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R'))) (whiskerRightIso (Iso.refl ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R))) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₂_eq_HKL₇₁ (R R' S S' : B) : cyclicShiftThetaHKF₁₂ R R' S S' = cyclicShiftThetaHKL₇₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₂ cyclicShiftThetaHKL₇₁
  rw [thetaHKSeg₃₈_eq_HKL₇₀_cut]

/-- `HKF₁₂` cut into segments. -/
def cyclicShiftThetaHKL₇₂ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R')) (cyclicShiftThetaHKSeg₄₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₃ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₇₁_eq_HKL₇₂ (R R' S S' : B) : cyclicShiftThetaHKL₇₁ R R' S S' = cyclicShiftThetaHKL₇₂ R R' S S' := by
  unfold cyclicShiftThetaHKL₇₁ cyclicShiftThetaHKL₇₂ cyclicShiftThetaHKL₇₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₁₂_eq_HKL₇₂_cut (R R' S S' : B) : cyclicShiftThetaHKF₁₂ R R' S S' = cyclicShiftThetaHKL₇₂ R R' S S' := by
  rw [thetaHKF₁₂_eq_HKL₇₁, thetaHKL₇₁_eq_HKL₇₂]

/-- `HKD₃₅` with `HKF₁₂` cut into segments. -/
def cyclicShiftThetaHKL₇₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₆₄ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R') ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₇₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₆₅_eq_HKL₇₃ (R R' S S' : B) : cyclicShiftThetaHKL₆₅ R R' S S' = cyclicShiftThetaHKL₇₃ R R' S S' := by
  unfold cyclicShiftThetaHKL₆₅ cyclicShiftThetaHKL₇₃
  rw [thetaHKF₁₂_eq_HKL₇₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₇Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₉ R R' S S') ((𝟙 R ⊗ₘ assoc S S' R') ≫ braid R (S ⊗ (S' ⊗ R')) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₄ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₇ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S S' R')) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₇Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₇x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₇Y R R' S S') ≪≫ whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S S' R')) _

theorem thetaHKPair₇_eq (R R' S S' : B) : cyclicShiftThetaHKPair₇ R R' S S' = cyclicShiftThetaHKPair₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₄g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₃ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₇₃_eq_HKF₁₄g (R R' S S' : B) : cyclicShiftThetaHKL₇₃ R R' S S' = cyclicShiftThetaHKF₁₄g R R' S S' := by
  unfold cyclicShiftThetaHKL₇₃ cyclicShiftThetaHKF₁₄g cyclicShiftThetaHKL₆₄ cyclicShiftThetaHKL₇₂ cyclicShiftThetaHKPair₇ cyclicShiftThetaHKPair₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 7. -/
def cyclicShiftThetaHKF₁₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇x R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₃ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₄g_eq_HKF₁₄ (R R' S S' : B) : cyclicShiftThetaHKF₁₄g R R' S S' = cyclicShiftThetaHKF₁₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₄g cyclicShiftThetaHKF₁₄
  rw [thetaHKPair₇_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₄₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (cyclicShiftThetaHJSeg₂ R R' S S') (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    hexR R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R S R')).symm) ((𝟙 S' ⊗ₘ braid R (S ⊗ R')))) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₃` cut into segments. -/
def cyclicShiftThetaHKL₇₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R)) ≪⊗≫
    cyclicShiftThetaHKSeg₄₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₄₃_eq_HKL₇₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₃ R R' S S' = cyclicShiftThetaHKL₇₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₃ cyclicShiftThetaHKL₇₄ cyclicShiftThetaHKSeg₄₂ cyclicShiftThetaHKSeg₄₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₃_eq_HKL₇₄_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₃ R R' S S' = cyclicShiftThetaHKL₇₄ R R' S S' := by
  rw [thetaHKSeg₄₃_eq_HKL₇₄]

/-- `HKF₁₄` with `HKSeg₄₃` cut into segments. -/
def cyclicShiftThetaHKL₇₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇x R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₇₄ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₄_eq_HKL₇₅ (R R' S S' : B) : cyclicShiftThetaHKF₁₄ R R' S S' = cyclicShiftThetaHKL₇₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₄ cyclicShiftThetaHKL₇₅
  rw [thetaHKSeg₄₃_eq_HKL₇₄_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₇ (R R' S S' : B) := (whiskerLeftEquivUnit R (assocUnit S S' R')) ≪≫ ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm)

theorem thetaHKPairC₇_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₇ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₅g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇Y R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPairC₇ R R' S S') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₇₅_eq_HKF₁₅g (R R' S S' : B) : cyclicShiftThetaHKL₇₅ R R' S S' = cyclicShiftThetaHKF₁₅g R R' S S' := by
  unfold cyclicShiftThetaHKL₇₅ cyclicShiftThetaHKF₁₅g cyclicShiftThetaHKPair₇x cyclicShiftThetaHKL₇₄ cyclicShiftThetaHKPairC₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 7. -/
def cyclicShiftThetaHKF₁₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₁ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPair₇Y R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₄₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftThetaHKSeg₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKF₁₅g_eq_HKF₁₅ (R R' S S' : B) : cyclicShiftThetaHKF₁₅g R R' S S' = cyclicShiftThetaHKF₁₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₁₅g cyclicShiftThetaHKF₁₅
  rw [thetaHKPairC₇_eq]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₁₆g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₃₃ S' (hexR R S R')) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (whiskerRightIso (assocUnit S' S (R' ⊗ R)) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S' S R' R).symm) (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S' S R') R) (compCounit₂ (assocCounit S' (S ⊗ R') R) (whiskerLeftEquivCounit S' (assocCounit S R' R)))) (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
