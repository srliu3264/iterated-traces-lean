import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT26i

/-!
# Region 6f, Θ-half, Stage 3, part 26 — the head behind r1, r2 in elementary cells — part 10 of 16

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1, the elementarisation that H5–H8 need). `cyclicShiftThetaHeadG₂` (Region6fT25k: the head behind r1, r2) followed by `cyclicShiftThetaOmega` is the chain `cyclicShiftThetaHK₀` from `Word₀₂` to the minimal word. Its three slides of `R` across the block — `(braidNat (𝟙 R) (assocInv S S' R'))⁻¹`, `(slideWhiskerRightFreeBreenI R S S' R')⁻¹`, `(braidNat (𝟙 R) (assoc S' S R'))⁻¹` — are written in elementary cells: BRK-A′ and BRK-A in their frame-free forms (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`, BrickSlideAssocFree) and YB-R (`whiskerNatRight_braidNatSndViaBreen_eq`, BrickYangBaxterTransport, with `tensorRightIso₆₆_symm`). Then every merge of the head (`(tensorLeftIso₃₃ S (hexR R S' R'))⁻¹`, `(hexR R S (S' ⊗ R'))⁻¹`) and of the slides cancels against a split of the next slide or of Ω (`hexR R S' (S ⊗ R')`, `tensorLeftIso₃₃ S' (hexR R S R')`): the automatic reducer brings the inverse pairs together by exchanges and by the triangle identities; four places need a choice that it does not make by itself — `assocNat (b_{S,S'}, U_{R'}, U_R)` is read as the mate of `a•`'s naturality (so that the letter `a_{S⊗S',R',R}` made by a merge survives), SL-mid at `(R, ν_{S',S}, R')` is read backwards (the head's kill of `ν_{S',S}` moves to the slot `(R ⊗ −) ⊗ R'`, in front of `a_{R,S'⊗S,R'}`), and a zigzag is put on `a_{R,S',S⊗R'}` at `(pentagonator R S' S R')⁻¹`. Result: `cyclicShiftThetaHeadE₁`, 36 elementary cells, with `dressing₀_headΘ₁₀_omega_eq : D₀ ≪≫ HeadΘ₁₀ ≪≫ Ω = Step1 ≪≫ Step2 ≪≫ HeadE₁`. Written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h6.py`).

This module:
* reduction step 22: slide whiskerRightEquivCounit (assocCounit S' S R') R before, then cancel; cancel (pentagonator S' S R' R).symm with step 37 (right, 1 runs)
* reduction step 23: cancel whiskerRightEquivUnit (assocUnit S' S R') R with step 35 (right, 2 runs)
* reduction step 24: exchange blocks [0,2) and [2,30) (R) to enable a cancellation
* reduction step 25: slide assocUnit R (S ⊗ S') R' after, then cancel; cancel (assocCounit R (S ⊗ S') R').symm with step 30 (right, 1 runs)
* the three slides of `R` elementarised: BRK-A′ and BRK-A frame-free (`braidNat_assocInv_eq_free`, `braidNat_assoc_symm_eq_free`), YB-R
* reduction step 1: slide assocUnit (S' ⊗ S) R' R after, then cancel; cancel (assocCounit (S' ⊗ S) R' R).symm with step 4 (right, 1 runs)

Continued in Region6fT26k.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₄₈_eq_HKL₁₇₃ (R R' S S' : B) : cyclicShiftThetaHKF₄₈ R R' S S' = cyclicShiftThetaHKL₁₇₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₈ cyclicShiftThetaHKL₁₇₃ cyclicShiftThetaHKPair₂₄x cyclicShiftThetaHKSeg₉₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₄₈_eq_HKL₁₇₃_cut (R R' S S' : B) : cyclicShiftThetaHKF₄₈ R R' S S' = cyclicShiftThetaHKL₁₇₃ R R' S S' := by
  rw [thetaHKF₄₈_eq_HKL₁₇₃]

/-- `HKD₆₂` with `HKF₄₈` cut into segments. -/
def cyclicShiftThetaHKL₁₇₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKL₁₇₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₂_eq_HKL₁₇₄ (R R' S S' : B) : cyclicShiftThetaHKD₆₂ R R' S S' = cyclicShiftThetaHKL₁₇₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₂ cyclicShiftThetaHKL₁₇₄
  rw [thetaHKF₄₈_eq_HKL₁₇₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (hexR R (S' ⊗ S) R') (assoc S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (tensorIdLeft S' S (braid R R')).symm (assoc S' S (R' ⊗ R)) ≪≫ assocNat (𝟙 S') (𝟙 S) (braid R R')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ (braid R (S' ⊗ S) ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S' S R R').symm) ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (tensorRightIso₃₃ (hexR R S' S) R') (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') ((tensorLeftIso₃₃ S' (hexR R S R')).symm) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') ((𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (braid R S') (𝟙 S) (𝟙 R') ≪≫ whiskerLeftIso (assoc (R ⊗ S') S R') (tensorIdRight (braid R S') S R')) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ braid R (S ⊗ R')) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R') (whiskerRightIso ((hexR R S' (S ⊗ R')).symm) ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator R S' S R').symm) (braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (cyclicShiftThetaHKSeg₃₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' S R') ≫ braid R (S' ⊗ (S ⊗ R')) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₅₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (tensorLeftIso₃₃ S' (hexR R S R')) ≪⊗≫
    Iso.refl _

/-- `HKSeg₉₅` cut into segments. -/
def cyclicShiftThetaHKL₁₇₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ assoc S' (S ⊗ R') R ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (pentagonator S' S R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₉₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₉₅_eq_HKL₁₇₅ (R R' S S' : B) : cyclicShiftThetaHKSeg₉₅ R R' S S' = cyclicShiftThetaHKL₁₇₅ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₉₅ cyclicShiftThetaHKL₁₇₅ slideAssocHexR cyclicShiftThetaHKSeg₉₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₉₅_eq_HKL₁₇₅_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₉₅ R R' S S' = cyclicShiftThetaHKL₁₇₅ R R' S S' := by
  rw [thetaHKSeg₉₅_eq_HKL₁₇₅]

/-- `HKD₆₂` with `HKSeg₉₅` cut into segments. -/
def cyclicShiftThetaHKL₁₇₆ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKL₁₇₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₇₅ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₇₄_eq_HKL₁₇₆ (R R' S S' : B) : cyclicShiftThetaHKL₁₇₄ R R' S S' = cyclicShiftThetaHKL₁₇₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₇₄ cyclicShiftThetaHKL₁₇₆
  rw [thetaHKSeg₉₅_eq_HKL₁₇₅_cut]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₁₈ (R R' S S' : B) := ((pentagonator S' S R' R).symm) ≪≫ (pentagonator S' S R' R)

theorem thetaHKPairC₁₈_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₁₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 22 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₄₉g (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPairC₁₈ R R' S S') (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₇₆_eq_HKF₄₉g (R R' S S' : B) : cyclicShiftThetaHKL₁₇₆ R R' S S' = cyclicShiftThetaHKF₄₉g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₇₆ cyclicShiftThetaHKF₄₉g cyclicShiftThetaHKL₁₇₃ cyclicShiftThetaHKL₁₇₅ cyclicShiftThetaHKPairC₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 22. -/
def cyclicShiftThetaHKF₄₉ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₉₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₉g_eq_HKF₄₉ (R R' S S' : B) : cyclicShiftThetaHKF₄₉g R R' S S' = cyclicShiftThetaHKF₄₉ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₉g cyclicShiftThetaHKF₄₉
  rw [thetaHKPairC₁₈_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₉₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₀Y R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₈₈ R R' S S') ≪⊗≫
    Iso.refl _

/-- `HKF₃₉` cut into segments. -/
def cyclicShiftThetaHKL₁₇₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightEquivUnit (assocUnit S' S R') R) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₉ R R' S S') ((assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₃₉_eq_HKL₁₇₇ (R R' S S' : B) : cyclicShiftThetaHKF₃₉ R R' S S' = cyclicShiftThetaHKL₁₇₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₃₉ cyclicShiftThetaHKL₁₇₇ cyclicShiftThetaHKSeg₉₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKF₃₉_eq_HKL₁₇₇_cut (R R' S S' : B) : cyclicShiftThetaHKF₃₉ R R' S S' = cyclicShiftThetaHKL₁₇₇ R R' S S' := by
  rw [thetaHKF₃₉_eq_HKL₁₇₇]

/-- `HKSeg₉₇` with `HKF₃₉` cut into segments. -/
def cyclicShiftThetaHKL₁₇₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₇₇ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₉₇_eq_HKL₁₇₈ (R R' S S' : B) : cyclicShiftThetaHKSeg₉₇ R R' S S' = cyclicShiftThetaHKL₁₇₈ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₉₇ cyclicShiftThetaHKL₁₇₈
  rw [thetaHKF₃₉_eq_HKL₁₇₇_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₂₅Y (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKSeg₉₉ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₅ (R R' S S' : B) := whiskerLeftIso _ (whiskerRightEquivUnit (assocUnit S' S R') R) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₂₅Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₅x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₂₅Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerRightEquivUnit (assocUnit S' S R') R)

theorem thetaHKPair₂₅_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₅ R R' S S' = cyclicShiftThetaHKPair₂₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 23 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₀g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₅ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₇₈_eq_HKF₅₀g (R R' S S' : B) : cyclicShiftThetaHKL₁₇₈ R R' S S' = cyclicShiftThetaHKF₅₀g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₇₈ cyclicShiftThetaHKF₅₀g cyclicShiftThetaHKL₁₇₇ cyclicShiftThetaHKPair₂₅ cyclicShiftThetaHKPair₂₅Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 23. -/
def cyclicShiftThetaHKF₅₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₅x R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₀g_eq_HKF₅₀ (R R' S S' : B) : cyclicShiftThetaHKF₅₀g R R' S S' = cyclicShiftThetaHKF₅₀ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₀g cyclicShiftThetaHKF₅₀
  rw [thetaHKPair₂₅_eq]

theorem thetaHKSeg₉₇_eq_HKF₅₀_d (R R' S S' : B) : cyclicShiftThetaHKSeg₉₇ R R' S S' = cyclicShiftThetaHKF₅₀ R R' S S' := by
  rw [thetaHKSeg₉₇_eq_HKL₁₇₈, thetaHKL₁₇₈_eq_HKF₅₀g, thetaHKF₅₀g_eq_HKF₅₀]

/-- `HKF₄₉` with `HKSeg₉₇` replaced by `HKF₅₀`. -/
def cyclicShiftThetaHKD₆₃ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₅₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKF₄₉_eq_HKD₆₃ (R R' S S' : B) : cyclicShiftThetaHKF₄₉ R R' S S' = cyclicShiftThetaHKD₆₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₄₉ cyclicShiftThetaHKD₆₃
  rw [thetaHKSeg₉₇_eq_HKF₅₀_d]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₆ (R R' S S' : B) := whiskerRightIso (whiskerRightEquivUnit (assocUnit S' S R') R) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)))

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₆x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R))) ≪≫ whiskerRightIso (whiskerRightEquivUnit (assocUnit S' S R') R) _

theorem thetaHKPair₂₆_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₆ R R' S S' = cyclicShiftThetaHKPair₂₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 23 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₁g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₅Y R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (cyclicShiftThetaHKPair₂₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₀_eq_HKF₅₁g (R R' S S' : B) : cyclicShiftThetaHKF₅₀ R R' S S' = cyclicShiftThetaHKF₅₁g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₀ cyclicShiftThetaHKF₅₁g cyclicShiftThetaHKPair₂₅x cyclicShiftThetaHKPair₂₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 23. -/
def cyclicShiftThetaHKF₅₁ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₅Y R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (cyclicShiftThetaHKPair₂₆x R R' S S') ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' S R') R).symm) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₁g_eq_HKF₅₁ (R R' S S' : B) : cyclicShiftThetaHKF₅₁g R R' S S' = cyclicShiftThetaHKF₅₁ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₁g cyclicShiftThetaHKF₅₁
  rw [thetaHKPair₂₆_eq]

theorem thetaHKF₅₀_eq_HKF₅₁_d (R R' S S' : B) : cyclicShiftThetaHKF₅₀ R R' S S' = cyclicShiftThetaHKF₅₁ R R' S S' := by
  rw [thetaHKF₅₀_eq_HKF₅₁g, thetaHKF₅₁g_eq_HKF₅₁]

/-- `HKD₆₃` with `HKF₅₀` replaced by `HKF₅₁`. -/
def cyclicShiftThetaHKD₆₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₅₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₃_eq_HKD₆₄ (R R' S S' : B) : cyclicShiftThetaHKD₆₃ R R' S S' = cyclicShiftThetaHKD₆₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₃ cyclicShiftThetaHKD₆₄
  rw [thetaHKF₅₀_eq_HKF₅₁_d]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₁₉ (R R' S S' : B) := (whiskerRightEquivUnit (assocUnit S' S R') R) ≪≫ ((whiskerRightEquivUnit (assocUnit S' S R') R).symm)

theorem thetaHKPairC₁₉_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₁₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 23 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₂g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₅Y R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (cyclicShiftThetaHKPairC₁₉ R R' S S') (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₁_eq_HKF₅₂g (R R' S S' : B) : cyclicShiftThetaHKF₅₁ R R' S S' = cyclicShiftThetaHKF₅₂g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₁ cyclicShiftThetaHKF₅₂g cyclicShiftThetaHKPair₂₆x cyclicShiftThetaHKPairC₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 23. -/
def cyclicShiftThetaHKF₅₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₅Y R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₂g_eq_HKF₅₂ (R R' S S' : B) : cyclicShiftThetaHKF₅₂g R R' S S' = cyclicShiftThetaHKF₅₂ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₂g cyclicShiftThetaHKF₅₂
  rw [thetaHKPairC₁₉_eq]

theorem thetaHKF₅₁_eq_HKF₅₂_d (R R' S S' : B) : cyclicShiftThetaHKF₅₁ R R' S S' = cyclicShiftThetaHKF₅₂ R R' S S' := by
  rw [thetaHKF₅₁_eq_HKF₅₂g, thetaHKF₅₂g_eq_HKF₅₂]

/-- `HKD₆₄` with `HKF₅₁` replaced by `HKF₅₂`. -/
def cyclicShiftThetaHKD₆₅ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKF₅₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₄_eq_HKD₆₅ (R R' S S' : B) : cyclicShiftThetaHKD₆₄ R R' S S' = cyclicShiftThetaHKD₆₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₄ cyclicShiftThetaHKD₆₅
  rw [thetaHKF₅₁_eq_HKF₅₂_d]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (assocUnit R (S ⊗ S') R') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₁ (R R' S S' : B) :
    assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≅
      (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S R S' R').symm) ((𝟙 S ⊗ₘ assocInv R S' R')) ≪⊗≫
    whiskerLeftIso ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') ((whiskerLeftEquivUnit S (assocUnit R S' R')).symm) ≪⊗≫
    Iso.refl _

/-- `HKPair₂₀Y` cut into segments. -/
def cyclicShiftThetaHKL₁₇₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≅
      assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₀ R R' S S') ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKPair₂₀Y_eq_HKL₁₇₉ (R R' S S' : B) : cyclicShiftThetaHKPair₂₀Y R R' S S' = cyclicShiftThetaHKL₁₇₉ R R' S S' := by
  unfold cyclicShiftThetaHKPair₂₀Y cyclicShiftThetaHKL₁₇₉ cyclicShiftThetaHKSeg₁₀₀ cyclicShiftThetaHKSeg₁₀₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKPair₂₀Y_eq_HKL₁₇₉_cut (R R' S S' : B) : cyclicShiftThetaHKPair₂₀Y R R' S S' = cyclicShiftThetaHKL₁₇₉ R R' S S' := by
  rw [thetaHKPair₂₀Y_eq_HKL₁₇₉]

/-- `HKSeg₉₉` with `HKPair₂₀Y` cut into segments. -/
def cyclicShiftThetaHKL₁₈₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₇₉ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (cyclicShiftThetaHKSeg₈₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₉₉_eq_HKL₁₈₀ (R R' S S' : B) : cyclicShiftThetaHKSeg₉₉ R R' S S' = cyclicShiftThetaHKL₁₈₀ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₉₉ cyclicShiftThetaHKL₁₈₀
  rw [thetaHKPair₂₀Y_eq_HKL₁₇₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S S') (𝟙 R')) (braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ((assocUnit (S' ⊗ S) R' R).symm) ≪⊗≫
    Iso.refl _

/-- `HKSeg₄₇` cut into segments. -/
def cyclicShiftThetaHKL₁₈₁ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ ((𝟙 R ⊗ₘ braid S S') ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assocInv (S' ⊗ S) R' R ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (cyclicShiftThetaHKSeg₁₀₂ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKSeg₄₇_eq_HKL₁₈₁ (R R' S S' : B) : cyclicShiftThetaHKSeg₄₇ R R' S S' = cyclicShiftThetaHKL₁₈₁ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₄₇ cyclicShiftThetaHKL₁₈₁ cyclicShiftThetaHKSeg₁₀₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₄₇_eq_HKL₁₈₁_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₄₇ R R' S S' = cyclicShiftThetaHKL₁₈₁ R R' S S' := by
  rw [thetaHKSeg₄₇_eq_HKL₁₈₁]

/-- `HKSeg₈₇` with `HKSeg₄₇` cut into segments. -/
def cyclicShiftThetaHKL₁₈₂ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₈₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftThetaHKL₁₈₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₈₇_eq_HKL₁₈₂ (R R' S S' : B) : cyclicShiftThetaHKSeg₈₇ R R' S S' = cyclicShiftThetaHKL₁₈₂ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₈₇ cyclicShiftThetaHKL₁₈₂
  rw [thetaHKSeg₄₇_eq_HKL₁₈₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₃ (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₈₆ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₄Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₃₁ R R' S S') (assocInv (S' ⊗ S) R' R) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₇` cut into segments. -/
def cyclicShiftThetaHKL₁₈₃ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (cyclicShiftThetaHKSeg₁₀₃ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₈₂_eq_HKL₁₈₃ (R R' S S' : B) : cyclicShiftThetaHKL₁₈₂ R R' S S' = cyclicShiftThetaHKL₁₈₃ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₈₂ cyclicShiftThetaHKL₁₈₃ cyclicShiftThetaHKL₁₈₁ cyclicShiftThetaHKSeg₁₀₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₈₇_eq_HKL₁₈₃_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₈₇ R R' S S' = cyclicShiftThetaHKL₁₈₃ R R' S S' := by
  rw [thetaHKSeg₈₇_eq_HKL₁₈₂, thetaHKL₁₈₂_eq_HKL₁₈₃]

/-- `HKSeg₈₈` with `HKSeg₈₇` cut into segments. -/
def cyclicShiftThetaHKL₁₈₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftThetaHKL₁₈₃ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKSeg₈₈_eq_HKL₁₈₄ (R R' S S' : B) : cyclicShiftThetaHKSeg₈₈ R R' S S' = cyclicShiftThetaHKL₁₈₄ R R' S S' := by
  unfold cyclicShiftThetaHKSeg₈₈ cyclicShiftThetaHKL₁₈₄
  rw [thetaHKSeg₈₇_eq_HKL₁₈₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftThetaHKSeg₁₀₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≅
      𝟙 (R ⊗ ((S' ⊗ S) ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R') ≪⊗≫
    Iso.refl _

/-- `HKSeg₈₈` cut into segments. -/
def cyclicShiftThetaHKL₁₈₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R') (cyclicShiftThetaHKSeg₁₀₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₈₄_eq_HKL₁₈₅ (R R' S S' : B) : cyclicShiftThetaHKL₁₈₄ R R' S S' = cyclicShiftThetaHKL₁₈₅ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₈₄ cyclicShiftThetaHKL₁₈₅ cyclicShiftThetaHKL₁₈₃ cyclicShiftThetaHKSeg₁₀₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHKSeg₈₈_eq_HKL₁₈₅_cut (R R' S S' : B) : cyclicShiftThetaHKSeg₈₈ R R' S S' = cyclicShiftThetaHKL₁₈₅ R R' S S' := by
  rw [thetaHKSeg₈₈_eq_HKL₁₈₄, thetaHKL₁₈₄_eq_HKL₁₈₅]

/-- `HKSeg₉₉` with `HKSeg₈₈` cut into segments. -/
def cyclicShiftThetaHKL₁₈₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKL₁₇₉ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (cyclicShiftThetaHKL₁₈₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHKL₁₈₀_eq_HKL₁₈₆ (R R' S S' : B) : cyclicShiftThetaHKL₁₈₀ R R' S S' = cyclicShiftThetaHKL₁₈₆ R R' S S' := by
  unfold cyclicShiftThetaHKL₁₈₀ cyclicShiftThetaHKL₁₈₆
  rw [thetaHKSeg₈₈_eq_HKL₁₈₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₂₇Y (R R' S S' : B) :
    (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₁ R R' S S') ((𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftThetaHKSeg₁₀₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₇ (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKSeg₁₀₀ R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHKPair₂₇Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₇x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪≫ whiskerRightIso (cyclicShiftThetaHKSeg₁₀₀ R R' S S') _

theorem thetaHKPair₂₇_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₇ R R' S S' = cyclicShiftThetaHKPair₂₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The merges of the head against the splits of the slides and of Ω, reduction step 24 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₃g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₂₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKL₁₈₆_eq_HKF₅₃g (R R' S S' : B) : cyclicShiftThetaHKL₁₈₆ R R' S S' = cyclicShiftThetaHKF₅₃g R R' S S' := by
  unfold cyclicShiftThetaHKL₁₈₆ cyclicShiftThetaHKF₅₃g cyclicShiftThetaHKL₁₇₉ cyclicShiftThetaHKL₁₈₅ cyclicShiftThetaHKPair₂₇ cyclicShiftThetaHKPair₂₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 24. -/
def cyclicShiftThetaHKF₅₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKPair₂₇x R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₃g_eq_HKF₅₃ (R R' S S' : B) : cyclicShiftThetaHKF₅₃g R R' S S' = cyclicShiftThetaHKF₅₃ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₃g cyclicShiftThetaHKF₅₃
  rw [thetaHKPair₂₇_eq]

theorem thetaHKSeg₉₉_eq_HKF₅₃_d (R R' S S' : B) : cyclicShiftThetaHKSeg₉₉ R R' S S' = cyclicShiftThetaHKF₅₃ R R' S S' := by
  rw [thetaHKSeg₉₉_eq_HKL₁₈₀, thetaHKL₁₈₀_eq_HKL₁₈₆, thetaHKL₁₈₆_eq_HKF₅₃g, thetaHKF₅₃g_eq_HKF₅₃]

/-- `HKPair₂₅Y` with `HKSeg₉₉` replaced by `HKF₅₃`. -/
def cyclicShiftThetaHKD₆₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₅₃ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKPair₂₅Y_eq_HKD₆₆ (R R' S S' : B) : cyclicShiftThetaHKPair₂₅Y R R' S S' = cyclicShiftThetaHKD₆₆ R R' S S' := by
  unfold cyclicShiftThetaHKPair₂₅Y cyclicShiftThetaHKD₆₆
  rw [thetaHKSeg₉₉_eq_HKF₅₃_d]

/-- `HKF₅₂` with `HKPair₂₅Y` replaced by `HKD₆₆`. -/
def cyclicShiftThetaHKD₆₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₆₆ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₂_eq_HKD₆₇ (R R' S S' : B) : cyclicShiftThetaHKF₅₂ R R' S S' = cyclicShiftThetaHKD₆₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₂ cyclicShiftThetaHKD₆₇
  rw [thetaHKPair₂₅Y_eq_HKD₆₆]

/-- `HKD₆₅` with `HKF₅₂` replaced by `HKD₆₇`. -/
def cyclicShiftThetaHKD₆₈ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₆₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₅_eq_HKD₆₈ (R R' S S' : B) : cyclicShiftThetaHKD₆₅ R R' S S' = cyclicShiftThetaHKD₆₈ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₅ cyclicShiftThetaHKD₆₈
  rw [thetaHKF₅₂_eq_HKD₆₇]

/-- The merges of the head against the splits of the slides and of Ω, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₄g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (whiskerRightIso (assocUnit R (S ⊗ S') R') (assoc R (S ⊗ S') R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₃_eq_HKF₅₄g (R R' S S' : B) : cyclicShiftThetaHKF₅₃ R R' S S' = cyclicShiftThetaHKF₅₄g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₃ cyclicShiftThetaHKF₅₄g cyclicShiftThetaHKPair₂₇x cyclicShiftThetaHKSeg₁₀₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 25. -/
def cyclicShiftThetaHKF₅₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (whiskerRightIso (λ_ (assoc R (S ⊗ S') R') ≪≫ (ρ_ (assoc R (S ⊗ S') R')).symm ≪≫ whiskerLeftIso (assoc R (S ⊗ S') R') ((assocCounit R (S ⊗ S') R').symm) ≪≫ (α_ (assoc R (S ⊗ S') R') (assocInv R (S ⊗ S') R') (assoc R (S ⊗ S') R')).symm) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) (assocInv R (S ⊗ S') R' ≫ assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₄g_eq_HKF₅₄ (R R' S S' : B) : cyclicShiftThetaHKF₅₄g R R' S S' = cyclicShiftThetaHKF₅₄ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₄g cyclicShiftThetaHKF₅₄
  rw [show whiskerRightIso (assocUnit R (S ⊗ S') R') (assoc R (S ⊗ S') R') = λ_ (assoc R (S ⊗ S') R') ≪≫ (ρ_ (assoc R (S ⊗ S') R')).symm ≪≫ whiskerLeftIso (assoc R (S ⊗ S') R') ((assocCounit R (S ⊗ S') R').symm) ≪≫ (α_ (assoc R (S ⊗ S') R') (assocInv R (S ⊗ S') R') (assoc R (S ⊗ S') R')).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit R (S ⊗ S') R') (assocCounit R (S ⊗ S') R') (assocUnit_assocCounit_left R (S ⊗ S') R')]

theorem thetaHKF₅₃_eq_HKF₅₄_d (R R' S S' : B) : cyclicShiftThetaHKF₅₃ R R' S S' = cyclicShiftThetaHKF₅₄ R R' S S' := by
  rw [thetaHKF₅₃_eq_HKF₅₄g, thetaHKF₅₄g_eq_HKF₅₄]

/-- `HKD₆₆` with `HKF₅₃` replaced by `HKF₅₄`. -/
def cyclicShiftThetaHKD₆₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₅₄ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₆_eq_HKD₆₉ (R R' S S' : B) : cyclicShiftThetaHKD₆₆ R R' S S' = cyclicShiftThetaHKD₆₉ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₆ cyclicShiftThetaHKD₆₉
  rw [thetaHKF₅₃_eq_HKF₅₄_d]

/-- `HKD₆₇` with `HKD₆₆` replaced by `HKD₆₉`. -/
def cyclicShiftThetaHKD₇₀ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₆₉ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₇_eq_HKD₇₀ (R R' S S' : B) : cyclicShiftThetaHKD₆₇ R R' S S' = cyclicShiftThetaHKD₇₀ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₇ cyclicShiftThetaHKD₇₀
  rw [thetaHKD₆₆_eq_HKD₆₉]

/-- `HKD₆₈` with `HKD₆₇` replaced by `HKD₇₀`. -/
def cyclicShiftThetaHKD₇₁ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₇₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₈_eq_HKD₇₁ (R R' S S' : B) : cyclicShiftThetaHKD₆₈ R R' S S' = cyclicShiftThetaHKD₇₁ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₈ cyclicShiftThetaHKD₇₁
  rw [thetaHKD₆₇_eq_HKD₇₀]

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₈ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit R (S ⊗ S') R').symm) ≪≫ whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₈x (R R' S S' : B) := whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) _ ≪≫ whiskerLeftIso _ ((assocCounit R (S ⊗ S') R').symm)

theorem thetaHKPair₂₈_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₈ R R' S S' = cyclicShiftThetaHKPair₂₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₅g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₈ R R' S S') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₄_eq_HKF₅₅g (R R' S S' : B) : cyclicShiftThetaHKF₅₄ R R' S S' = cyclicShiftThetaHKF₅₅g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₄ cyclicShiftThetaHKF₅₅g cyclicShiftThetaHKPair₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 25. -/
def cyclicShiftThetaHKF₅₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKPair₂₈x R R' S S') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftThetaHKSeg₁₀₄ R R' S S') (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₅g_eq_HKF₅₅ (R R' S S' : B) : cyclicShiftThetaHKF₅₅g R R' S S' = cyclicShiftThetaHKF₅₅ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₅g cyclicShiftThetaHKF₅₅
  rw [thetaHKPair₂₈_eq]

theorem thetaHKF₅₄_eq_HKF₅₅_d (R R' S S' : B) : cyclicShiftThetaHKF₅₄ R R' S S' = cyclicShiftThetaHKF₅₅ R R' S S' := by
  rw [thetaHKF₅₄_eq_HKF₅₅g, thetaHKF₅₅g_eq_HKF₅₅]

/-- `HKD₆₉` with `HKF₅₄` replaced by `HKF₅₅`. -/
def cyclicShiftThetaHKD₇₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₅₅ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₆₉_eq_HKD₇₂ (R R' S S' : B) : cyclicShiftThetaHKD₆₉ R R' S S' = cyclicShiftThetaHKD₇₂ R R' S S' := by
  unfold cyclicShiftThetaHKD₆₉ cyclicShiftThetaHKD₇₂
  rw [thetaHKF₅₄_eq_HKF₅₅_d]

/-- `HKD₇₀` with `HKD₆₉` replaced by `HKD₇₂`. -/
def cyclicShiftThetaHKD₇₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₇₂ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₀_eq_HKD₇₃ (R R' S S' : B) : cyclicShiftThetaHKD₇₀ R R' S S' = cyclicShiftThetaHKD₇₃ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₀ cyclicShiftThetaHKD₇₃
  rw [thetaHKD₆₉_eq_HKD₇₂]

/-- `HKD₇₁` with `HKD₇₀` replaced by `HKD₇₃`. -/
def cyclicShiftThetaHKD₇₄ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₇₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₁_eq_HKD₇₄ (R R' S S' : B) : cyclicShiftThetaHKD₇₁ R R' S S' = cyclicShiftThetaHKD₇₄ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₁ cyclicShiftThetaHKD₇₄
  rw [thetaHKD₇₀_eq_HKD₇₃]

/-- An inverse pair. -/
def cyclicShiftThetaHKPairC₂₀ (R R' S S' : B) := ((assocCounit R (S ⊗ S') R').symm) ≪≫ (assocCounit R (S ⊗ S') R')

theorem thetaHKPairC₂₀_eq (R R' S S' : B) : cyclicShiftThetaHKPairC₂₀ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The merges of the head against the splits of the slides and of Ω, reduction step 25 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₆g (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftThetaHKPairC₂₀ R R' S S') ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKF₅₅_eq_HKF₅₆g (R R' S S' : B) : cyclicShiftThetaHKF₅₅ R R' S S' = cyclicShiftThetaHKF₅₆g R R' S S' := by
  unfold cyclicShiftThetaHKF₅₅ cyclicShiftThetaHKF₅₆g cyclicShiftThetaHKPair₂₈x cyclicShiftThetaHKSeg₁₀₄ cyclicShiftThetaHKPairC₂₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The merges of the head against the splits of the slides and of Ω, reduction step 25. -/
def cyclicShiftThetaHKF₅₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R')) (cyclicShiftThetaHKPair₂₇Y R R' S S') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (braid S' S) (𝟙 R')) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid S S' ⊗ₘ 𝟙 R')) ≫ braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R (S' ⊗ S) R') (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis S' S) R')) (braid R ((S' ⊗ S) ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₆g_eq_HKF₅₆ (R R' S S' : B) : cyclicShiftThetaHKF₅₆g R R' S S' = cyclicShiftThetaHKF₅₆ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₆g cyclicShiftThetaHKF₅₆
  rw [thetaHKPairC₂₀_eq]

theorem thetaHKF₅₅_eq_HKF₅₆_d (R R' S S' : B) : cyclicShiftThetaHKF₅₅ R R' S S' = cyclicShiftThetaHKF₅₆ R R' S S' := by
  rw [thetaHKF₅₅_eq_HKF₅₆g, thetaHKF₅₆g_eq_HKF₅₆]

/-- `HKD₇₂` with `HKF₅₅` replaced by `HKF₅₆`. -/
def cyclicShiftThetaHKD₇₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaHKF₅₆ R R' S S' ≪⊗≫
    whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S' S) R').symm) (assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₂_eq_HKD₇₅ (R R' S S' : B) : cyclicShiftThetaHKD₇₂ R R' S S' = cyclicShiftThetaHKD₇₅ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₂ cyclicShiftThetaHKD₇₅
  rw [thetaHKF₅₅_eq_HKF₅₆_d]

/-- `HKD₇₃` with `HKD₇₂` replaced by `HKD₇₅`. -/
def cyclicShiftThetaHKD₇₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ assocInv R S' R') ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKD₇₅ R R' S S') (assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R') ≫ assoc (S' ⊗ S) R' R) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₃_eq_HKD₇₆ (R R' S S' : B) : cyclicShiftThetaHKD₇₃ R R' S S' = cyclicShiftThetaHKD₇₆ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₃ cyclicShiftThetaHKD₇₆
  rw [thetaHKD₇₂_eq_HKD₇₅]

/-- `HKD₇₄` with `HKD₇₃` replaced by `HKD₇₆`. -/
def cyclicShiftThetaHKD₇₇ (R R' S S' : B) :
    cyclicShiftWord₀₂ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (cyclicShiftThetaHKD₇₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ assoc R (S' ⊗ S) R' ≫ braid R ((S' ⊗ S) ⊗ R')) (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R' R ≫ assoc S' S (R' ⊗ R))) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHKSeg₉₈ R R' S S') (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem thetaHKD₇₄_eq_HKD₇₇ (R R' S S' : B) : cyclicShiftThetaHKD₇₄ R R' S S' = cyclicShiftThetaHKD₇₇ R R' S S' := by
  unfold cyclicShiftThetaHKD₇₄ cyclicShiftThetaHKD₇₇
  rw [thetaHKD₇₃_eq_HKD₇₆]

/-- `assocNat (braid S S') (𝟙 R') (𝟙 R)` as the mate of `a•`'s naturality: the unit of `a_{(S ⊗ S'),R',R}` in front, `(assocInvNat (braid S S') (𝟙 R') (𝟙 R))⁻¹`, the counit of `a_{(S' ⊗ S),R',R}` behind. -/
def cyclicShiftThetaHKM₁ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (whiskerRightIso ((assocInvNat (braid S S') (𝟙 R') (𝟙 R)).symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- The mate chain with `a•`'s naturality as the vertical mate of `a`'s. -/
def cyclicShiftThetaHKM₂ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (whiskerRightIso (vmate (assocCounit (S ⊗ S') R' R) (assocUnit (S' ⊗ S) R' R) (assocNat (braid S S') (𝟙 R') (𝟙 R)).symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKM₁_eq_HKM₂ (R R' S S' : B) : cyclicShiftThetaHKM₁ R R' S S' = cyclicShiftThetaHKM₂ R R' S S' := by
  unfold cyclicShiftThetaHKM₁ cyclicShiftThetaHKM₂
  rw [assocInvNat_symm_eq_vmate_weak (braid S S') (𝟙 R') (𝟙 R)]

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₇g (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (whiskerRightIso (assocUnit (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (whiskerRightIso (assocCounit (S ⊗ S') R' R) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHKM₂_eq_HKF₅₇g (R R' S S' : B) : cyclicShiftThetaHKM₂ R R' S S' = cyclicShiftThetaHKF₅₇g R R' S S' := by
  unfold cyclicShiftThetaHKM₂ cyclicShiftThetaHKF₅₇g vmate
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 1. -/
def cyclicShiftThetaHKF₅₇ (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R)) (λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (assocNat (braid S S') (𝟙 R') (𝟙 R)) (assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (whiskerRightIso (assocCounit (S ⊗ S') R' R) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) ≫ assocInv (S' ⊗ S) R' R ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

theorem thetaHKF₅₇g_eq_HKF₅₇ (R R' S S' : B) : cyclicShiftThetaHKF₅₇g R R' S S' = cyclicShiftThetaHKF₅₇ R R' S S' := by
  unfold cyclicShiftThetaHKF₅₇g cyclicShiftThetaHKF₅₇
  rw [show whiskerRightIso (assocUnit (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R) = λ_ (assoc (S' ⊗ S) R' R) ≪≫ (ρ_ (assoc (S' ⊗ S) R' R)).symm ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R' R) ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ (α_ (assoc (S' ⊗ S) R' R) (assocInv (S' ⊗ S) R' R) (assoc (S' ⊗ S) R' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S' ⊗ S) R' R) (assocCounit (S' ⊗ S) R' R) (assocUnit_assocCounit_left (S' ⊗ S) R' R)]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHKPair₂₉Y (R R' S S' : B) :
    assocInv (S ⊗ S') R' R ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ S') R' R) (assocNat (braid S S') (𝟙 R') (𝟙 R)) ≪⊗≫
    whiskerRightIso (assocCounit (S ⊗ S') R' R) ((braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHKPair₂₉ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S' ⊗ S) R' R).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHKPair₂₉Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHKPair₂₉x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHKPair₂₉Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit (S' ⊗ S) R' R).symm)

theorem thetaHKPair₂₉_eq (R R' S S' : B) : cyclicShiftThetaHKPair₂₉ R R' S S' = cyclicShiftThetaHKPair₂₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The mate chain of `assocNat (braid S S') (𝟙 R') (𝟙 R)`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftThetaHKF₅₈g (R R' S S' : B) :
    ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocUnit (S ⊗ S') R' R) (((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R) (cyclicShiftThetaHKPair₂₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R' R ≫ (braid S S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 R))) (assocCounit (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
