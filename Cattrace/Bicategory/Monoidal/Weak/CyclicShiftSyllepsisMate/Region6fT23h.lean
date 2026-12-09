import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT23g

/-!
# Region 6f, Θ-half, Stage 3, part 23 — H3f: the far move of the dressing `D₀` cancelled — part 8 of 8

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). H3f is the last piece of region H3: in `D₀ ≪≫ HeadA'` (the dressing `blockBraidDressing R S' S R'` followed by the head up to the far move, Region6fT20m–y) the far move R6 `braidInterchange R S' S R'` of the dressing meets the inverse far move of Γ' and cancels, and with it the dressing's R8 (`pentVar₂ S R R' S'`), R10, R11, R12, the frames Φ, Φ_L, Φ_e, BRK-A's faces 6 and 9 and Γ''s carry cells. Method: the chain is sorted by exchanges of disjoint blocks (`whiskerIso_exchange_left_right`) so that the fourteen cells that cancel form a window `cyclicShiftThetaHFW` on six letters; `a•`'s naturality at `(b_{R,S}, U, U)` is read as the vertical mate of `a`'s, the frames of the window are unfolded into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) where a step needs them, and the window is reduced to the identity by inverse pairs brought together by exchanges and by the triangle identities (`whiskerRightIso_unit_eq_of_triangle`, `whiskerRightIso_unit_symm_eq_of_triangle`, `ThreeBlockCells/DemateTransparency`). Every step is a named equation between explicit chains; the forms `cyclicShiftThetaHFF…` and pairs `cyclicShiftThetaHFPair…` are written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h3f.py`). Result: `dressing₀_headA_eq_f`, `dressing₀_headΘ₁₀_eq`.

This module:
* reduction step 18: slide assocUnit R S (R' ⊗ S') before, then cancel; cancel (assocCounit R S (R' ⊗ S')).symm with step 4 (right, 0 runs)
* reduction step 19: cancel (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm with step 3 (right, 0 runs)
* reduction step 20: cancel (tensorIdLeft R S (braid S' R')).symm with step 2 (right, 0 runs)
* reduction step 21: cancel braidInterchange R S' S R' with step 1 (right, 0 runs)
* **`thetaHFW_eq_refl`: the window is the identity**; lifted: the `f'`-part is `cyclicShiftThetaHFPre` alone, `cyclicShiftThetaHeadDf`, **`dressing₀_headA_eq_f`** (H3f) and `dressing₀_headΘ₁₀_eq : D₀ ≪≫ HeadΘ₁₀ = HeadDf ≪≫ ThetaLRestB`
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₃₇_eq_HFF₃₈g (R R' S S' : B) : cyclicShiftThetaHFF₃₇ R R' S S' = cyclicShiftThetaHFF₃₈g R R' S S' := by
  unfold cyclicShiftThetaHFF₃₇ cyclicShiftThetaHFF₃₈g cyclicShiftThetaHFPairC₁₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 18. -/
def cyclicShiftThetaHFF₃₈ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₃₈g_eq_HFF₃₈ (R R' S S' : B) : cyclicShiftThetaHFF₃₈g R R' S S' = cyclicShiftThetaHFF₃₈ R R' S S' := by
  unfold cyclicShiftThetaHFF₃₈g cyclicShiftThetaHFF₃₈
  rw [thetaHFPairC₁₆_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₁₇ (R R' S S' : B) := ((assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R'))

theorem thetaHFPairC₁₇_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₁₇ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The window of H3f, reduction step 19 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₃₉g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso ((tensorIdLeft R S (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPairC₁₇ R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso ((braidInterchange R S' S R').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₃₈_eq_HFF₃₉g (R R' S S' : B) : cyclicShiftThetaHFF₃₈ R R' S S' = cyclicShiftThetaHFF₃₉g R R' S S' := by
  unfold cyclicShiftThetaHFF₃₈ cyclicShiftThetaHFF₃₉g cyclicShiftThetaHFPair₅Y cyclicShiftThetaHFPairC₁₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 19. -/
def cyclicShiftThetaHFF₃₉ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso ((tensorIdLeft R S (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (Iso.refl (assocInv R S (S' ⊗ R') ≫ ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid S' R'))) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso ((braidInterchange R S' S R').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₃₉g_eq_HFF₃₉ (R R' S S' : B) : cyclicShiftThetaHFF₃₉g R R' S S' = cyclicShiftThetaHFF₃₉ R R' S S' := by
  unfold cyclicShiftThetaHFF₃₉g cyclicShiftThetaHFF₃₉
  rw [thetaHFPairC₁₇_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₁₈ (R R' S S' : B) := ((tensorIdLeft R S (braid S' R')).symm) ≪≫ (tensorIdLeft R S (braid S' R'))

theorem thetaHFPairC₁₈_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₁₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The window of H3f, reduction step 20 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₄₀g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHFPairC₁₈ R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso ((braidInterchange R S' S R').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₃₉_eq_HFF₄₀g (R R' S S' : B) : cyclicShiftThetaHFF₃₉ R R' S S' = cyclicShiftThetaHFF₄₀g R R' S S' := by
  unfold cyclicShiftThetaHFF₃₉ cyclicShiftThetaHFF₄₀g cyclicShiftThetaHFPairC₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 20. -/
def cyclicShiftThetaHFF₄₀ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (Iso.refl ((𝟙 (R ⊗ S) ⊗ₘ braid S' R'))) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso ((braidInterchange R S' S R').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₄₀g_eq_HFF₄₀ (R R' S S' : B) : cyclicShiftThetaHFF₄₀g R R' S S' = cyclicShiftThetaHFF₄₀ R R' S S' := by
  unfold cyclicShiftThetaHFF₄₀g cyclicShiftThetaHFF₄₀
  rw [thetaHFPairC₁₈_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₁₉ (R R' S S' : B) := (braidInterchange R S' S R') ≪≫ ((braidInterchange R S' S R').symm)

theorem thetaHFPairC₁₉_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₁₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The window of H3f, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₄₁g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (cyclicShiftThetaHFPairC₁₉ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₄₀_eq_HFF₄₁g (R R' S S' : B) : cyclicShiftThetaHFF₄₀ R R' S S' = cyclicShiftThetaHFF₄₁g R R' S S' := by
  unfold cyclicShiftThetaHFF₄₀ cyclicShiftThetaHFF₄₁g cyclicShiftThetaHFPairC₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 21. -/
def cyclicShiftThetaHFF₄₁ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (Iso.refl ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R'))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₄₁g_eq_HFF₄₁ (R R' S S' : B) : cyclicShiftThetaHFF₄₁g R R' S S' = cyclicShiftThetaHFF₄₁ R R' S S' := by
  unfold cyclicShiftThetaHFF₄₁g cyclicShiftThetaHFF₄₁
  rw [thetaHFPairC₁₉_eq]

theorem thetaHFW_eq_last (R R' S S' : B) : cyclicShiftThetaHFW R R' S S' = cyclicShiftThetaHFF₄₁ R R' S S' := by
  rw [thetaHFW_eq_HFW₁g, thetaHFW₁g_eq_HFW₁, thetaHFW₁_eq_HFF₁g, thetaHFF₁g_eq_HFF₁, thetaHFF₁_eq_HFF₂g, thetaHFF₂g_eq_HFF₂, thetaHFF₂_eq_HFF₃g, thetaHFF₃g_eq_HFF₃, thetaHFF₃_eq_HFF₄g, thetaHFF₄g_eq_HFF₄, thetaHFF₄_eq_HFF₅g, thetaHFF₅g_eq_HFF₅, thetaHFF₅_eq_HFF₆g, thetaHFF₆g_eq_HFF₆, thetaHFF₆_eq_HFF₇g, thetaHFF₇g_eq_HFF₇, thetaHFF₇_eq_HFF₈g, thetaHFF₈g_eq_HFF₈, thetaHFF₈_eq_HFF₉g, thetaHFF₉g_eq_HFF₉, thetaHFF₉_eq_HFF₁₀g, thetaHFF₁₀g_eq_HFF₁₀, thetaHFF₁₀_eq_HFF₁₁g, thetaHFF₁₁g_eq_HFF₁₁, thetaHFF₁₁_eq_HFF₁₂g, thetaHFF₁₂g_eq_HFF₁₂, thetaHFF₁₂_eq_HFF₁₃g, thetaHFF₁₃g_eq_HFF₁₃, thetaHFF₁₃_eq_HFF₁₄g, thetaHFF₁₄g_eq_HFF₁₄, thetaHFF₁₄_eq_HFF₁₅g, thetaHFF₁₅g_eq_HFF₁₅, thetaHFF₁₅_eq_HFF₁₆g, thetaHFF₁₆g_eq_HFF₁₆, thetaHFF₁₆_eq_HFF₁₇g, thetaHFF₁₇g_eq_HFF₁₇, thetaHFF₁₇_eq_HFF₁₈g, thetaHFF₁₈g_eq_HFF₁₈, thetaHFF₁₈_eq_HFF₁₉g, thetaHFF₁₉g_eq_HFF₁₉, thetaHFF₁₉_eq_HFF₂₀g, thetaHFF₂₀g_eq_HFF₂₀, thetaHFF₂₀_eq_HFF₂₁g, thetaHFF₂₁g_eq_HFF₂₁, thetaHFF₂₁_eq_HFF₂₂g, thetaHFF₂₂g_eq_HFF₂₂, thetaHFF₂₂_eq_HFF₂₃g, thetaHFF₂₃g_eq_HFF₂₃, thetaHFF₂₃_eq_HFF₂₄g, thetaHFF₂₄g_eq_HFF₂₄, thetaHFF₂₄_eq_HFF₂₅g, thetaHFF₂₅g_eq_HFF₂₅, thetaHFF₂₅_eq_HFF₂₆g, thetaHFF₂₆g_eq_HFF₂₆, thetaHFF₂₆_eq_HFF₂₇g, thetaHFF₂₇g_eq_HFF₂₇, thetaHFF₂₇_eq_HFF₂₈g, thetaHFF₂₈g_eq_HFF₂₈, thetaHFF₂₈_eq_HFF₂₉g, thetaHFF₂₉g_eq_HFF₂₉, thetaHFF₂₉_eq_HFF₃₀g, thetaHFF₃₀g_eq_HFF₃₀, thetaHFF₃₀_eq_HFF₃₁g, thetaHFF₃₁g_eq_HFF₃₁, thetaHFF₃₁_eq_HFF₃₂g, thetaHFF₃₂g_eq_HFF₃₂, thetaHFF₃₂_eq_HFF₃₃g, thetaHFF₃₃g_eq_HFF₃₃, thetaHFF₃₃_eq_HFF₃₄g, thetaHFF₃₄g_eq_HFF₃₄, thetaHFF₃₄_eq_HFF₃₅g, thetaHFF₃₅g_eq_HFF₃₅, thetaHFF₃₅_eq_HFF₃₆g, thetaHFF₃₆g_eq_HFF₃₆, thetaHFF₃₆_eq_HFF₃₇g, thetaHFF₃₇g_eq_HFF₃₇, thetaHFF₃₇_eq_HFF₃₈g, thetaHFF₃₈g_eq_HFF₃₈, thetaHFF₃₈_eq_HFF₃₉g, thetaHFF₃₉g_eq_HFF₃₉, thetaHFF₃₉_eq_HFF₄₀g, thetaHFF₄₀g_eq_HFF₄₀, thetaHFF₄₀_eq_HFF₄₁g, thetaHFF₄₁g_eq_HFF₄₁]

set_option linter.unusedSimpArgs false in
/-- **The window of H3f is the identity**: the far move of the dressing, `pentVar₂ S R R' S'`, R10, R11, R12, Φ, faces 6 and 9, Φ_L, Φ_e, Γ''s carry cells and the inverse far move compose to the identity of their six letters (inverse pairs brought together by exchanges, the triangle identities of `a ⊣ a•` and its whiskerings, `a•`'s naturality as the mate of `a`'s). -/
theorem thetaHFW_eq_refl (R R' S S' : B) : cyclicShiftThetaHFW R R' S S' = Iso.refl _ := by
  rw [thetaHFW_eq_last]
  unfold cyclicShiftThetaHFF₄₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The `f'`-part of `HeadDA` with the window replaced by the identity. -/
def cyclicShiftThetaHFDf₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPre R R' S S') ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (Iso.refl (assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

theorem thetaHFdf₂_eq_HFDf₄ (R R' S S' : B) : cyclicShiftThetaHFdf₂ R R' S S' = cyclicShiftThetaHFDf₄ R R' S S' := by
  unfold cyclicShiftThetaHFdf₂ cyclicShiftThetaHFDf₄
  rw [thetaHFW_eq_refl]

/-- The `f'`-part of `HeadDA` after H3f: only the cells that stay. -/
def cyclicShiftThetaHFdf₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPre R R' S S') ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFDf₄_eq_HFdf₃ (R R' S S' : B) : cyclicShiftThetaHFDf₄ R R' S S' = cyclicShiftThetaHFdf₃ R R' S S' := by
  unfold cyclicShiftThetaHFDf₄ cyclicShiftThetaHFdf₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem thetaHFdf_eq_f (R R' S S' : B) : cyclicShiftThetaHFdf R R' S S' = cyclicShiftThetaHFdf₃ R R' S S' := by
  rw [thetaHFdf_eq_HFDf₁g, thetaHFDf₁g_eq_HFDf₁, thetaHFDf₁_eq_HFDf₂g, thetaHFDf₂g_eq_HFDf₂, thetaHFDf₂_eq_HFDf₃g, thetaHFDf₃g_eq_HFDf₃, thetaHFDf₃_eq_HFdf₂, thetaHFdf₂_eq_HFDf₄, thetaHFDf₄_eq_HFdf₃]

/-- `HeadDA` with the far moves cancelled. -/
def cyclicShiftThetaHeadDA₄ (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFdf₃ R R' S S') (assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHFp R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R')) (whiskerRightIso (cyclicShiftThetaHFm R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem thetaHeadDA₃_eq_HeadDA₄ (R R' S S' : B) : cyclicShiftThetaHeadDA₃ R R' S S' = cyclicShiftThetaHeadDA₄ R R' S S' := by
  unfold cyclicShiftThetaHeadDA₃ cyclicShiftThetaHeadDA₄
  rw [thetaHFdf_eq_f]

/-- **H3f's result**: `D₀ ≪≫ HeadA'` with the far move of the dressing cancelled: the P-brick frame, the cells of the dressing and of the head that stay on the letters of `f'` (`cyclicShiftThetaHFPre`: R4, R5, `pentVar₁ R S S' R'`, `assocNat (U_R, b_{S',S}, U_{R'})`, `FrontFrame`), the `P'`-cells (`cyclicShiftThetaHFp`: three frame cells, Φ_m, Φ_R), the mixed cells (`cyclicShiftThetaHFm`: the Yang–Baxter `tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')`, its closing, `assocNat (U_S, U_R, b_{R',S'})⁻¹`, a unit constraint). No far move. -/
def cyclicShiftThetaHeadDf (R R' S S' : B) :
    cyclicShiftOpenWord₀ R R' S S' ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ R) S' R' ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (whiskerRightIso ((cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPre R R' S S') ((𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftThetaHFp R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R')) (whiskerRightIso (cyclicShiftThetaHFm R R' S S') (assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHeadDA₄_eq_HeadDf (R R' S S' : B) : cyclicShiftThetaHeadDA₄ R R' S S' = cyclicShiftThetaHeadDf R R' S S' := by
  unfold cyclicShiftThetaHeadDA₄ cyclicShiftThetaHeadDf cyclicShiftThetaHFdf₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **H3f.** The dressing followed by the head up to the far move, with the two far moves cancelled. -/
theorem dressing₀_headA_eq_f (R R' S S' : B) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftThetaHeadA' R R' S S' = cyclicShiftThetaHeadDf R R' S S' := by
  rw [dressing₀_headA_eq, thetaHeadDA_eq_HeadDA₁g, thetaHeadDA₁g_eq_HeadDA₁, thetaHeadDA₁_eq_HeadDA₂, thetaHeadDA₂_eq_HeadDA₃, thetaHeadDA₃_eq_HeadDA₄, thetaHeadDA₄_eq_HeadDf]

/-- The head of the Θ-half behind the dressing, after H1–H3: `D₀ ≪≫ HeadΘ₁₀ = HeadDf ≪≫ ThetaLRestB`. -/
theorem dressing₀_headΘ₁₀_eq (R R' S S' : B) :
    cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleHeadΘ₁₀ R R' S S' =
      cyclicShiftThetaHeadDf R R' S S' ≪≫ cyclicShiftThetaLRestB R R' S S' := by
  rw [middleΘ_head₁₁, middleΘ_head₁₂, middleΘ_head₁₃, headΘ₁₃_split, thetaHeadA_eq_A', ← Iso.trans_assoc, dressing₀_headA_eq_f]

end BraidedMonoidalBicategory
end Cattrace
