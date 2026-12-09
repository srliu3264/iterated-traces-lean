import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT23e

/-!
# Region 6f, Θ-half, Stage 3, part 23 — H3f: the far move of the dressing `D₀` cancelled — part 6 of 8

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). H3f is the last piece of region H3: in `D₀ ≪≫ HeadA'` (the dressing `blockBraidDressing R S' S R'` followed by the head up to the far move, Region6fT20m–y) the far move R6 `braidInterchange R S' S R'` of the dressing meets the inverse far move of Γ' and cancels, and with it the dressing's R8 (`pentVar₂ S R R' S'`), R10, R11, R12, the frames Φ, Φ_L, Φ_e, BRK-A's faces 6 and 9 and Γ''s carry cells. Method: the chain is sorted by exchanges of disjoint blocks (`whiskerIso_exchange_left_right`) so that the fourteen cells that cancel form a window `cyclicShiftThetaHFW` on six letters; `a•`'s naturality at `(b_{R,S}, U, U)` is read as the vertical mate of `a`'s, the frames of the window are unfolded into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) where a step needs them, and the window is reduced to the identity by inverse pairs brought together by exchanges and by the triangle identities (`whiskerRightIso_unit_eq_of_triangle`, `whiskerRightIso_unit_symm_eq_of_triangle`, `ThreeBlockCells/DemateTransparency`). Every step is a named equation between explicit chains; the forms `cyclicShiftThetaHFF…` and pairs `cyclicShiftThetaHFPair…` are written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h3f.py`). Result: `dressing₀_headA_eq_f`, `dressing₀_headΘ₁₀_eq`.

This module:
* reduction step 10: slide (whiskerLeftEquivUnit R (assocUnit S R' S')).symm before, then cancel; cancel (whiskerLeftEquivCounit R (assocCounit S R' S')).symm with step 11 (right, 1 runs)
* reduction step 11: exchange blocks [4,10) and [10,12) to enable a cancellation
* reduction step 12: slide whiskerRightEquivUnit (assocUnit R S R') S' after, then cancel; cancel (whiskerRightEquivCounit (assocCounit R S R') S').symm with step 12 (right, 1 runs)

Continued in Region6fT23g.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₂₀_eq_HFF₂₁g (R R' S S' : B) : cyclicShiftThetaHFF₂₀ R R' S S' = cyclicShiftThetaHFF₂₁g R R' S S' := by
  unfold cyclicShiftThetaHFF₂₀ cyclicShiftThetaHFF₂₁g
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 10. -/
def cyclicShiftThetaHFF₂₁ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit S R' S')).symm) (assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocUnit R (S ⊗ R') S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S R' S')) (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (pentagonator R S R' S') ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ (𝟙 R ⊗ₘ assoc S R' S')) (whiskerRightIso (compCounit₂ (assocCounit (R ⊗ S) R' S') (assocCounit R S (R' ⊗ S'))) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) ((𝟙 R ⊗ₘ assocInv S R' S'))) (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₂₁g_eq_HFF₂₁ (R R' S S' : B) : cyclicShiftThetaHFF₂₁g R R' S S' = cyclicShiftThetaHFF₂₁ R R' S S' := by
  unfold cyclicShiftThetaHFF₂₁g cyclicShiftThetaHFF₂₁
  rw [show α_ ((𝟙 R ⊗ₘ assocInv S R' S')) ((𝟙 R ⊗ₘ assoc S R' S')) ((𝟙 R ⊗ₘ assocInv S R' S')) ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S')) ((whiskerLeftEquivUnit R (assocUnit S R' S')).symm) ≪≫ ρ_ ((𝟙 R ⊗ₘ assocInv S R' S')) ≪≫ (λ_ ((𝟙 R ⊗ₘ assocInv S R' S'))).symm = whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) ((𝟙 R ⊗ₘ assocInv S R' S')) from (whiskerRightIso_unit_symm_eq_of_triangle ((whiskerLeftEquivCounit R (assocCounit S R' S')).symm) ((whiskerLeftEquivUnit R (assocUnit S R' S')).symm) (whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left R S R' S')).symm]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₁₆Y (R R' S S' : B) :
    assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≅
      (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (assocUnit R (S ⊗ R') S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S') (whiskerRightIso (whiskerLeftEquivUnit R (assocUnit S R' S')) (assocInv R (S ⊗ R') S')) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (pentagonator R S R' S') ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S')) ≪⊗≫
    whiskerRightIso (compCounit₂ (assocCounit (R ⊗ S) R' S') (assocCounit R S (R' ⊗ S'))) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁₆ (R R' S S' : B) := whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit S R' S')).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHFPair₁₆Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁₆x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHFPair₁₆Y R R' S S') ≪≫ whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit S R' S')).symm) _

theorem thetaHFPair₁₆_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁₆ R R' S S' = cyclicShiftThetaHFPair₁₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The window of H3f, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₂₂g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆ R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) ((𝟙 R ⊗ₘ assocInv S R' S'))) (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₂₁_eq_HFF₂₂g (R R' S S' : B) : cyclicShiftThetaHFF₂₁ R R' S S' = cyclicShiftThetaHFF₂₂g R R' S S' := by
  unfold cyclicShiftThetaHFF₂₁ cyclicShiftThetaHFF₂₂g cyclicShiftThetaHFPair₁₆ cyclicShiftThetaHFPair₁₆Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 10. -/
def cyclicShiftThetaHFF₂₂ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆x R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) ((𝟙 R ⊗ₘ assocInv S R' S'))) (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₂₂g_eq_HFF₂₂ (R R' S S' : B) : cyclicShiftThetaHFF₂₂g R R' S S' = cyclicShiftThetaHFF₂₂ R R' S S' := by
  unfold cyclicShiftThetaHFF₂₂g cyclicShiftThetaHFF₂₂
  rw [thetaHFPair₁₆_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₁₀ (R R' S S' : B) := ((whiskerLeftEquivCounit R (assocCounit S R' S')).symm) ≪≫ (whiskerLeftEquivCounit R (assocCounit S R' S'))

theorem thetaHFPairC₁₀_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₁₀ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The window of H3f, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₂₃g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPairC₁₀ R R' S S') ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₂₂_eq_HFF₂₃g (R R' S S' : B) : cyclicShiftThetaHFF₂₂ R R' S S' = cyclicShiftThetaHFF₂₃g R R' S S' := by
  unfold cyclicShiftThetaHFF₂₂ cyclicShiftThetaHFF₂₃g cyclicShiftThetaHFPair₁₆x cyclicShiftThetaHFPairC₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 10. -/
def cyclicShiftThetaHFF₂₃ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₂₃g_eq_HFF₂₃ (R R' S S' : B) : cyclicShiftThetaHFF₂₃g R R' S S' = cyclicShiftThetaHFF₂₃ R R' S S' := by
  unfold cyclicShiftThetaHFF₂₃g cyclicShiftThetaHFF₂₃
  rw [thetaHFPairC₁₀_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₁₇X (R R' S S' : B) :
    assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≅
      (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightEquivUnit (assocUnit R S R') S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₁₇Y (R R' S S' : B) :
    assoc (R ⊗ S) R' S' ≅
      (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ S) R' S') (assocUnit R S (R' ⊗ S')) ≪⊗≫
    whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁₇ (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₁₇X R R' S S') _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHFPair₁₇Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁₇x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHFPair₁₇Y R R' S S') ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₁₇X R R' S S') _

theorem thetaHFPair₁₇_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁₇ R R' S S' = cyclicShiftThetaHFPair₁₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The window of H3f, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₂₄g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₇ R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₂₃_eq_HFF₂₄g (R R' S S' : B) : cyclicShiftThetaHFF₂₃ R R' S S' = cyclicShiftThetaHFF₂₄g R R' S S' := by
  unfold cyclicShiftThetaHFF₂₃ cyclicShiftThetaHFF₂₄g cyclicShiftThetaHFPair₁₇ cyclicShiftThetaHFPair₁₇X cyclicShiftThetaHFPair₁₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 11. -/
def cyclicShiftThetaHFF₂₄ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₇x R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₂₄g_eq_HFF₂₄ (R R' S S' : B) : cyclicShiftThetaHFF₂₄g R R' S S' = cyclicShiftThetaHFF₂₄ R R' S S' := by
  unfold cyclicShiftThetaHFF₂₄g cyclicShiftThetaHFF₂₄
  rw [thetaHFPair₁₇_eq]

/-- The window of H3f, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₂₅g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (cyclicShiftThetaHFPair₁₇Y R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') ((assoc R S R' ⊗ₘ 𝟙 S'))) (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₂₄_eq_HFF₂₅g (R R' S S' : B) : cyclicShiftThetaHFF₂₄ R R' S S' = cyclicShiftThetaHFF₂₅g R R' S S' := by
  unfold cyclicShiftThetaHFF₂₄ cyclicShiftThetaHFF₂₅g cyclicShiftThetaHFPair₁₇x cyclicShiftThetaHFPair₁₇X
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 12. -/
def cyclicShiftThetaHFF₂₅ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (cyclicShiftThetaHFPair₁₇Y R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (λ_ ((assoc R S R' ⊗ₘ 𝟙 S')) ≪≫ (ρ_ ((assoc R S R' ⊗ₘ 𝟙 S'))).symm ≪≫ whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S')) ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ≪≫ (α_ ((assoc R S R' ⊗ₘ 𝟙 S')) ((assocInv R S R' ⊗ₘ 𝟙 S')) ((assoc R S R' ⊗ₘ 𝟙 S'))).symm) (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₂₅g_eq_HFF₂₅ (R R' S S' : B) : cyclicShiftThetaHFF₂₅g R R' S S' = cyclicShiftThetaHFF₂₅ R R' S S' := by
  unfold cyclicShiftThetaHFF₂₅g cyclicShiftThetaHFF₂₅
  rw [show whiskerRightIso (whiskerRightEquivUnit (assocUnit R S R') S') ((assoc R S R' ⊗ₘ 𝟙 S')) = λ_ ((assoc R S R' ⊗ₘ 𝟙 S')) ≪≫ (ρ_ ((assoc R S R' ⊗ₘ 𝟙 S'))).symm ≪≫ whiskerLeftIso ((assoc R S R' ⊗ₘ 𝟙 S')) ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ≪≫ (α_ ((assoc R S R' ⊗ₘ 𝟙 S')) ((assocInv R S R' ⊗ₘ 𝟙 S')) ((assoc R S R' ⊗ₘ 𝟙 S'))).symm from whiskerRightIso_unit_eq_of_triangle (whiskerRightEquivUnit (assocUnit R S R') S') (whiskerRightEquivCounit (assocCounit R S R') S') (whiskerRightEquiv_assocUnit_assocCounit_left R S R' S')]

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁₈ (R R' S S' : B) := whiskerLeftIso _ ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁₈x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') _ ≪≫ whiskerLeftIso _ ((whiskerRightEquivCounit (assocCounit R S R') S').symm)

theorem thetaHFPair₁₈_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁₈ R R' S S' = cyclicShiftThetaHFPair₁₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The window of H3f, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₂₆g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (cyclicShiftThetaHFPair₁₇Y R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₈ R R' S S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₂₅_eq_HFF₂₆g (R R' S S' : B) : cyclicShiftThetaHFF₂₅ R R' S S' = cyclicShiftThetaHFF₂₆g R R' S S' := by
  unfold cyclicShiftThetaHFF₂₅ cyclicShiftThetaHFF₂₆g cyclicShiftThetaHFPair₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 12. -/
def cyclicShiftThetaHFF₂₆ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (cyclicShiftThetaHFPair₁₇Y R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₈x R R' S S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₂₆g_eq_HFF₂₆ (R R' S S' : B) : cyclicShiftThetaHFF₂₆g R R' S S' = cyclicShiftThetaHFF₂₆ R R' S S' := by
  unfold cyclicShiftThetaHFF₂₆g cyclicShiftThetaHFF₂₆
  rw [thetaHFPair₁₈_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₁₁ (R R' S S' : B) := ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ≪≫ (whiskerRightEquivCounit (assocCounit R S R') S')

theorem thetaHFPairC₁₁_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₁₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The window of H3f, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₂₇g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso (cyclicShiftThetaHFPair₁₇Y R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₆Y R R' S S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (cyclicShiftThetaHFPairC₁₁ R R' S S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
