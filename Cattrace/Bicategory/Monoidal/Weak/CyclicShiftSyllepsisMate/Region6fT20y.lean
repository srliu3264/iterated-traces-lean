import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20x

/-!
# Region 6f, Θ-half, Stage 3, part 20y — H3e (iii): the merge exchanged to the split; `S ⊗ hexR R R' S'` cancelled

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). On the window
`cyclicShiftThetaHE₄` (Region6fT20x): BRK-A's face 7, the merge `(tensorLeftIso₃₃ S (hexR R R' S'))⁻¹`, is exchanged after Φ_L, face 9 and Φ_e (letters on
its left; pair `cyclicShiftThetaHEPair3`) and after Φ_R (letters on its right; pair `cyclicShiftThetaHEPair4`), meets the split and the two cancel
(`cyclicShiftThetaHEPairC`). Result on the window: `cyclicShiftThetaHE` — face 6 (`assocNat (U_S, b_{R,R'}, U_{S'})`), Φ_L, face 9, Φ_e, Φ_R, the
Yang–Baxter `tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')`, the closing `(hexRVar₁TensorLeft S R S' R')⁻¹` and `assocNat (U_S, U_R, b_{R',S'})⁻¹`;
`thetaHE₀_eq`. Lifted: **`thetaHeadPd_eq_e : cyclicShiftThetaHeadPd = cyclicShiftThetaHeadPe`** and `thetaHeadA'_eq_e` — the head up to the far move
with no `hexR R S R'`, no `hexR R S (R'⊗S')` and no `S ⊗ hexR R R' S'`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

def cyclicShiftThetaHEPair3Y (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (cyclicShiftThetaHEPhiL R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHEPair3 (R R' S S' : B) := whiskerLeftIso _ ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ≪≫ whiskerRightIso (cyclicShiftThetaHEPair3Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftThetaHEPair3x (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHEPair3Y R R' S S') _ ≪≫ whiskerLeftIso _ ((tensorLeftIso₃₃ S (hexR R R' S')).symm)

theorem thetaHEPair3_eq (R R' S S' : B) : cyclicShiftThetaHEPair3 R R' S S' = cyclicShiftThetaHEPair3x R R' S S' :=
  whiskerIso_exchange_left_right _ _

def cyclicShiftThetaHE₅g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHEPair3 R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₄_eq_HE₅g (R R' S S' : B) : cyclicShiftThetaHE₄ R R' S S' = cyclicShiftThetaHE₅g R R' S S' := by
  unfold cyclicShiftThetaHE₄ cyclicShiftThetaHE₅g cyclicShiftThetaHEPair3 cyclicShiftThetaHEPair3Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- H3e, step 5: the merge exchanged after Φ_L, face 9 and Φ_e (letters on its left). -/
def cyclicShiftThetaHE₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHEPair3x R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHE₅g_eq_HE₅ (R R' S S' : B) : cyclicShiftThetaHE₅g R R' S S' = cyclicShiftThetaHE₅ R R' S S' := by
  unfold cyclicShiftThetaHE₅g cyclicShiftThetaHE₅
  rw [thetaHEPair3_eq]

/-- Exchange pair (before). -/
def cyclicShiftThetaHEPair4 (R R' S S' : B) := whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftThetaHEPhiR R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftThetaHEPair4x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftThetaHEPhiR R R' S S') ≪≫ whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) _

theorem thetaHEPair4_eq (R R' S S' : B) : cyclicShiftThetaHEPair4 R R' S S' = cyclicShiftThetaHEPair4x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

def cyclicShiftThetaHE₆g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (cyclicShiftThetaHEPair4 R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₅_eq_HE₆g (R R' S S' : B) : cyclicShiftThetaHE₅ R R' S S' = cyclicShiftThetaHE₆g R R' S S' := by
  unfold cyclicShiftThetaHE₅ cyclicShiftThetaHE₆g cyclicShiftThetaHEPair3x cyclicShiftThetaHEPair3Y cyclicShiftThetaHEPair4
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- H3e, step 6: the merge exchanged after Φ_R: it meets the split. -/
def cyclicShiftThetaHE₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (cyclicShiftThetaHEPair4x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHE₆g_eq_HE₆ (R R' S S' : B) : cyclicShiftThetaHE₆g R R' S S' = cyclicShiftThetaHE₆ R R' S S' := by
  unfold cyclicShiftThetaHE₆g cyclicShiftThetaHE₆
  rw [thetaHEPair4_eq]

/-- An inverse pair. -/
def cyclicShiftThetaHEPairC (R R' S S' : B) := ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ≪≫ (tensorLeftIso₃₃ S (hexR R R' S'))

theorem thetaHEPairC_eq (R R' S S' : B) : cyclicShiftThetaHEPairC R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

def cyclicShiftThetaHE₇g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (cyclicShiftThetaHEPairC R R' S S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₆_eq_HE₇g (R R' S S' : B) : cyclicShiftThetaHE₆ R R' S S' = cyclicShiftThetaHE₇g R R' S S' := by
  unfold cyclicShiftThetaHE₆ cyclicShiftThetaHE₇g cyclicShiftThetaHEPair4x cyclicShiftThetaHEPairC
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- H3e, step 7: the merge and the split of `S ⊗ hexR R R' S'` cancelled. -/
def cyclicShiftThetaHE₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHE₇g_eq_HE₇ (R R' S S' : B) : cyclicShiftThetaHE₇g R R' S S' = cyclicShiftThetaHE₇ R R' S S' := by
  unfold cyclicShiftThetaHE₇g cyclicShiftThetaHE₇
  rw [thetaHEPairC_eq]

/-- **H3e's result on its window**: face 6, Φ_L, face 9, Φ_e, Φ_R, the Yang–Baxter `tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')`, the closing `(hexRVar₁TensorLeft S R S' R')⁻¹`, `assocNat (U_S, U_R, b_{R',S'})⁻¹` — no `S ⊗ hexR R R' S'`. -/
def cyclicShiftThetaHE (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S'))) (cyclicShiftThetaHEPhiR R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₇_eq_HE (R R' S S' : B) : cyclicShiftThetaHE₇ R R' S S' = cyclicShiftThetaHE R R' S S' := by
  unfold cyclicShiftThetaHE₇ cyclicShiftThetaHE
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaHE₀_eq (R R' S S' : B) : cyclicShiftThetaHE₀ R R' S S' = cyclicShiftThetaHE R R' S S' := by
  rw [thetaHE₀_eq_HE₁, thetaHE₁_eq_HE₂g, thetaHE₂g_eq_HE₂, thetaHE₂_eq_HE₃g, thetaHE₃g_eq_HE₃, thetaHE₃_eq_HE₄g, thetaHE₄g_eq_HE₄, thetaHE₄_eq_HE₅g, thetaHE₅g_eq_HE₅, thetaHE₅_eq_HE₆g, thetaHE₆g_eq_HE₆, thetaHE₆_eq_HE₇g, thetaHE₇g_eq_HE₇, thetaHE₇_eq_HE]

/-- **H3e's result**: `HeadPd` with the merge `(tensorLeftIso₃₃ S (hexR R R' S'))⁻¹` of BRK-A's face 7 cancelled against the opening of YB-L (the window `cyclicShiftThetaHE`). -/
def cyclicShiftThetaHeadPe (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assoc S R' (R ⊗ S')) (whiskerRightIso ((blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S') (whiskerRightIso ((assocCounit (S ⊗ R') R S').symm) ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') (((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') (whiskerRightIso (cyclicShiftThetaH3PhiM R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (cyclicShiftThetaHE R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHeadPd₁_eq_HeadPe (R R' S S' : B) : cyclicShiftThetaHeadPd₁ R R' S S' = cyclicShiftThetaHeadPe R R' S S' := by
  unfold cyclicShiftThetaHeadPd₁ cyclicShiftThetaHeadPe
  rw [thetaHE₀_eq]

/-- **H3e.** -/
theorem thetaHeadPd_eq_e (R R' S S' : B) : cyclicShiftThetaHeadPd R R' S S' = cyclicShiftThetaHeadPe R R' S S' := by
  rw [thetaHeadPd_eq_HeadPd₁, thetaHeadPd₁_eq_HeadPe]

/-- The head chain `HeadA'` with H3c, H3d and H3e applied. -/
theorem thetaHeadA'_eq_e (R R' S S' : B) :
    cyclicShiftThetaHeadA' R R' S S' =
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) (cyclicShiftPBrickPFrame S S' R R').symm) (assoc (S' ⊗ S) R' R))) ≪⊗≫ whiskerRightIso (cyclicShiftThetaHeadPe R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫ Iso.refl _ : cyclicShiftOpenWord₀Θ R R' S S' ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S' S R' ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) := by
  rw [thetaHeadA'_eq_d, thetaHeadPd_eq_e]

end BraidedMonoidalBicategory
end Cattrace
