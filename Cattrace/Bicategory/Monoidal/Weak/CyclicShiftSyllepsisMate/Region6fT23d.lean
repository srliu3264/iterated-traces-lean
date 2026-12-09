import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT23c

/-!
# Region 6f, Θ-half, Stage 3, part 23 — H3f: the far move of the dressing `D₀` cancelled — part 4 of 8

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). H3f is the last piece of region H3: in `D₀ ≪≫ HeadA'` (the dressing `blockBraidDressing R S' S R'` followed by the head up to the far move, Region6fT20m–y) the far move R6 `braidInterchange R S' S R'` of the dressing meets the inverse far move of Γ' and cancels, and with it the dressing's R8 (`pentVar₂ S R R' S'`), R10, R11, R12, the frames Φ, Φ_L, Φ_e, BRK-A's faces 6 and 9 and Γ''s carry cells. Method: the chain is sorted by exchanges of disjoint blocks (`whiskerIso_exchange_left_right`) so that the fourteen cells that cancel form a window `cyclicShiftThetaHFW` on six letters; `a•`'s naturality at `(b_{R,S}, U, U)` is read as the vertical mate of `a`'s, the frames of the window are unfolded into their primitive cells (unit and counit insertions and kills of `a ⊣ a•` and its whiskerings, pentagonators) where a step needs them, and the window is reduced to the identity by inverse pairs brought together by exchanges and by the triangle identities (`whiskerRightIso_unit_eq_of_triangle`, `whiskerRightIso_unit_symm_eq_of_triangle`, `ThreeBlockCells/DemateTransparency`). Every step is a named equation between explicit chains; the forms `cyclicShiftThetaHFF…` and pairs `cyclicShiftThetaHFPair…` are written by the chain engine of `CR_cs` (`local/lsptree/Scratch/G1/CR/eng/gen_h3f.py`). Result: `dressing₀_headA_eq_f`, `dressing₀_headΘ₁₀_eq`.

This module:
* reduction step 5: slide (assocCounit R S (R' ⊗ S')).symm after, then cancel; cancel assocUnit R S (R' ⊗ S') with step 26 (right, 0 runs)
* reduction step 6: slide (assocUnit (S ⊗ R) R' S').symm after, then cancel; cancel (assocCounit (S ⊗ R) R' S').symm with step 7 (right, 1 runs)
* reduction step 7: cancel (assocNat (braid R S) (𝟙 R') (𝟙 S')).symm with step 16 (right, 1 runs)
* reduction step 8: cancel (tensorIdRight (braid R S) R' S').symm with step 15 (right, 1 runs)

Continued in Region6fT23e.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₈_eq_HFF₉g (R R' S S' : B) : cyclicShiftThetaHFF₈ R R' S S' = cyclicShiftThetaHFF₉g R R' S S' := by
  unfold cyclicShiftThetaHFF₈ cyclicShiftThetaHFF₉g cyclicShiftThetaH3dPhiE demateRight cyclicShiftThetaH3dThetaE cyclicShiftThetaH3dEtaPre
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 5. -/
def cyclicShiftThetaHFF₉ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (S ⊗ R) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₉Y R R' S S') (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (λ_ (assocInv R S (R' ⊗ S')) ≪≫ (ρ_ (assocInv R S (R' ⊗ S'))).symm ≪≫ whiskerLeftIso (assocInv R S (R' ⊗ S')) (assocUnit R S (R' ⊗ S')) ≪≫ (α_ (assocInv R S (R' ⊗ S')) (assoc R S (R' ⊗ S')) (assocInv R S (R' ⊗ S'))).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocUnit R S (R' ⊗ S')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₉g_eq_HFF₉ (R R' S S' : B) : cyclicShiftThetaHFF₉g R R' S S' = cyclicShiftThetaHFF₉ R R' S S' := by
  unfold cyclicShiftThetaHFF₉g cyclicShiftThetaHFF₉
  rw [show whiskerRightIso ((assocCounit R S (R' ⊗ S')).symm) (assocInv R S (R' ⊗ S')) = λ_ (assocInv R S (R' ⊗ S')) ≪≫ (ρ_ (assocInv R S (R' ⊗ S'))).symm ≪≫ whiskerLeftIso (assocInv R S (R' ⊗ S')) (assocUnit R S (R' ⊗ S')) ≪≫ (α_ (assocInv R S (R' ⊗ S')) (assoc R S (R' ⊗ S')) (assocInv R S (R' ⊗ S'))).symm from whiskerRightIso_unit_eq_of_triangle ((assocCounit R S (R' ⊗ S')).symm) ((assocUnit R S (R' ⊗ S')).symm) ((by have h := (assocInvAdj R S (R' ⊗ S')).left_triangle_explicit; rw [assocInvAdj_unit, assocInvAdj_counit] at h; exact h))]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₅ (R R' S S' : B) := (assocUnit R S (R' ⊗ S')) ≪≫ ((assocUnit R S (R' ⊗ S')).symm)

theorem thetaHFPairC₅_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The window of H3f, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₀g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (S ⊗ R) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₉Y R R' S S') (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (cyclicShiftThetaHFPairC₅ R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₉_eq_HFF₁₀g (R R' S S' : B) : cyclicShiftThetaHFF₉ R R' S S' = cyclicShiftThetaHFF₁₀g R R' S S' := by
  unfold cyclicShiftThetaHFF₉ cyclicShiftThetaHFF₁₀g cyclicShiftThetaHFPairC₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 5. -/
def cyclicShiftThetaHFF₁₀ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (S ⊗ R) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₉Y R R' S S') (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso (Iso.refl (𝟙 _)) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₁₀g_eq_HFF₁₀ (R R' S S' : B) : cyclicShiftThetaHFF₁₀g R R' S S' = cyclicShiftThetaHFF₁₀ R R' S S' := by
  unfold cyclicShiftThetaHFF₁₀g cyclicShiftThetaHFF₁₀
  rw [thetaHFPairC₅_eq]

/-- The window of H3f, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₁g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (S ⊗ R) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((tensorIdRight (braid R S) R' S').symm) (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso ((assocNat (braid R S) (𝟙 R') (𝟙 S')).symm) (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso ((assocUnit (S ⊗ R) R' S').symm) (assoc (S ⊗ R) R' S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₁₀_eq_HFF₁₁g (R R' S S' : B) : cyclicShiftThetaHFF₁₀ R R' S S' = cyclicShiftThetaHFF₁₁g R R' S S' := by
  unfold cyclicShiftThetaHFF₁₀ cyclicShiftThetaHFF₁₁g cyclicShiftThetaHFPair₉Y vmate
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 6. -/
def cyclicShiftThetaHFF₁₁ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocCounit (S ⊗ R) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((tensorIdRight (braid R S) R' S').symm) (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') (whiskerRightIso ((assocNat (braid R S) (𝟙 R') (𝟙 S')).symm) (assocInv (S ⊗ R) R' S' ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (α_ (assoc (S ⊗ R) R' S') (assocInv (S ⊗ R) R' S') (assoc (S ⊗ R) R' S') ≪≫ whiskerLeftIso (assoc (S ⊗ R) R' S') (assocCounit (S ⊗ R) R' S') ≪≫ ρ_ (assoc (S ⊗ R) R' S') ≪≫ (λ_ (assoc (S ⊗ R) R' S')).symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₁₁g_eq_HFF₁₁ (R R' S S' : B) : cyclicShiftThetaHFF₁₁g R R' S S' = cyclicShiftThetaHFF₁₁ R R' S S' := by
  unfold cyclicShiftThetaHFF₁₁g cyclicShiftThetaHFF₁₁
  rw [show whiskerRightIso ((assocUnit (S ⊗ R) R' S').symm) (assoc (S ⊗ R) R' S') = α_ (assoc (S ⊗ R) R' S') (assocInv (S ⊗ R) R' S') (assoc (S ⊗ R) R' S') ≪≫ whiskerLeftIso (assoc (S ⊗ R) R' S') (assocCounit (S ⊗ R) R' S') ≪≫ ρ_ (assoc (S ⊗ R) R' S') ≪≫ (λ_ (assoc (S ⊗ R) R' S')).symm from whiskerRightIso_unit_symm_eq_of_triangle (assocUnit (S ⊗ R) R' S') (assocCounit (S ⊗ R) R' S') (assocUnit_assocCounit_left (S ⊗ R) R' S')]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₁₂Y (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≅
      (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) ((tensorIdRight (braid R S) R' S').symm) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S') ((assocNat (braid R S) (𝟙 R') (𝟙 S')).symm) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁₂ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S ⊗ R) R' S').symm) ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₁₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₁₂Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit (S ⊗ R) R' S').symm)

theorem thetaHFPair₁₂_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁₂ R R' S S' = cyclicShiftThetaHFPair₁₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The window of H3f, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₂g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₁₂ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (α_ (assoc (S ⊗ R) R' S') (assocInv (S ⊗ R) R' S') (assoc (S ⊗ R) R' S') ≪≫ whiskerLeftIso (assoc (S ⊗ R) R' S') (assocCounit (S ⊗ R) R' S') ≪≫ ρ_ (assoc (S ⊗ R) R' S') ≪≫ (λ_ (assoc (S ⊗ R) R' S')).symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₁₁_eq_HFF₁₂g (R R' S S' : B) : cyclicShiftThetaHFF₁₁ R R' S S' = cyclicShiftThetaHFF₁₂g R R' S S' := by
  unfold cyclicShiftThetaHFF₁₁ cyclicShiftThetaHFF₁₂g cyclicShiftThetaHFPair₁₂ cyclicShiftThetaHFPair₁₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 6. -/
def cyclicShiftThetaHFF₁₂ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₁₂x R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (α_ (assoc (S ⊗ R) R' S') (assocInv (S ⊗ R) R' S') (assoc (S ⊗ R) R' S') ≪≫ whiskerLeftIso (assoc (S ⊗ R) R' S') (assocCounit (S ⊗ R) R' S') ≪≫ ρ_ (assoc (S ⊗ R) R' S') ≪≫ (λ_ (assoc (S ⊗ R) R' S')).symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₁₂g_eq_HFF₁₂ (R R' S S' : B) : cyclicShiftThetaHFF₁₂g R R' S S' = cyclicShiftThetaHFF₁₂ R R' S S' := by
  unfold cyclicShiftThetaHFF₁₂g cyclicShiftThetaHFF₁₂
  rw [thetaHFPair₁₂_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₆ (R R' S S' : B) := ((assocCounit (S ⊗ R) R' S').symm) ≪≫ (assocCounit (S ⊗ R) R' S')

theorem thetaHFPairC₆_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₆ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The window of H3f, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₃g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₁₂Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') (whiskerRightIso (cyclicShiftThetaHFPairC₆ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₁₂_eq_HFF₁₃g (R R' S S' : B) : cyclicShiftThetaHFF₁₂ R R' S S' = cyclicShiftThetaHFF₁₃g R R' S S' := by
  unfold cyclicShiftThetaHFF₁₂ cyclicShiftThetaHFF₁₃g cyclicShiftThetaHFPair₁₂x cyclicShiftThetaHFPairC₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 6. -/
def cyclicShiftThetaHFF₁₃ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₁₂Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S') (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₁₃g_eq_HFF₁₃ (R R' S S' : B) : cyclicShiftThetaHFF₁₃g R R' S S' = cyclicShiftThetaHFF₁₃ R R' S S' := by
  unfold cyclicShiftThetaHFF₁₃g cyclicShiftThetaHFF₁₃
  rw [thetaHFPairC₆_eq]

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁₃ (R R' S S' : B) := whiskerLeftIso _ ((assocNat (braid R S) (𝟙 R') (𝟙 S')).symm) ≪≫ whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') _ ≪≫ whiskerLeftIso _ ((assocNat (braid R S) (𝟙 R') (𝟙 S')).symm)

theorem thetaHFPair₁₃_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁₃ R R' S S' = cyclicShiftThetaHFPair₁₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The window of H3f, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₄g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((tensorIdRight (braid R S) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₃ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₁₃_eq_HFF₁₄g (R R' S S' : B) : cyclicShiftThetaHFF₁₃ R R' S S' = cyclicShiftThetaHFF₁₄g R R' S S' := by
  unfold cyclicShiftThetaHFF₁₃ cyclicShiftThetaHFF₁₄g cyclicShiftThetaHFPair₁₂Y cyclicShiftThetaHFPair₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 7. -/
def cyclicShiftThetaHFF₁₄ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((tensorIdRight (braid R S) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₃x R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₁₄g_eq_HFF₁₄ (R R' S S' : B) : cyclicShiftThetaHFF₁₄g R R' S S' = cyclicShiftThetaHFF₁₄ R R' S S' := by
  unfold cyclicShiftThetaHFF₁₄g cyclicShiftThetaHFF₁₄
  rw [thetaHFPair₁₃_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHFPairC₇ (R R' S S' : B) := ((assocNat (braid R S) (𝟙 R') (𝟙 S')).symm) ≪≫ (assocNat (braid R S) (𝟙 R') (𝟙 S'))

theorem thetaHFPairC₇_eq (R R' S S' : B) : cyclicShiftThetaHFPairC₇ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The window of H3f, reduction step 7 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₅g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((tensorIdRight (braid R S) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHFPairC₇ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem thetaHFF₁₄_eq_HFF₁₅g (R R' S S' : B) : cyclicShiftThetaHFF₁₄ R R' S S' = cyclicShiftThetaHFF₁₅g R R' S S' := by
  unfold cyclicShiftThetaHFF₁₄ cyclicShiftThetaHFF₁₅g cyclicShiftThetaHFPair₁₃x cyclicShiftThetaHFPairC₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The window of H3f, reduction step 7. -/
def cyclicShiftThetaHFF₁₅ (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((tensorIdRight (braid R S) R' S').symm) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S')) (whiskerRightIso ((assocCounit (R ⊗ S) R' S').symm) ((braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (Iso.refl (assoc (R ⊗ S) R' S' ≫ (braid R S ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S')))) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

theorem thetaHFF₁₅g_eq_HFF₁₅ (R R' S S' : B) : cyclicShiftThetaHFF₁₅g R R' S S' = cyclicShiftThetaHFF₁₅ R R' S S' := by
  unfold cyclicShiftThetaHFF₁₅g cyclicShiftThetaHFF₁₅
  rw [thetaHFPairC₇_eq]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftThetaHFPair₁₄Y (R R' S S' : B) :
    assocInv R S (R' ⊗ S') ≅
      (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S')) ((assocCounit (R ⊗ S) R' S').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (assoc (R ⊗ S) R' S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHFPair₁₄ (R R' S S' : B) := whiskerLeftIso _ ((tensorIdRight (braid R S) R' S').symm) ≪≫ whiskerRightIso (cyclicShiftThetaHFPair₁₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHFPair₁₄x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHFPair₁₄Y R R' S S') _ ≪≫ whiskerLeftIso _ ((tensorIdRight (braid R S) R' S').symm)

theorem thetaHFPair₁₄_eq (R R' S S' : B) : cyclicShiftThetaHFPair₁₄ R R' S S' = cyclicShiftThetaHFPair₁₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The window of H3f, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftThetaHFF₁₆g (R R' S S' : B) :
    assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≅
      assocInv R S (S' ⊗ R') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (braidInterchange R S' S R') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R')).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')).symm) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaHFPair₁₄ R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (assocUnit R S (R' ⊗ S')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso ((pentagonator R S R' S').symm) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S') (assoc R (S ⊗ R') S' ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (assocCounit R (S ⊗ R') S') ((𝟙 R ⊗ₘ assoc S R' S') ≫ assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHFPair₅Y R R' S S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
