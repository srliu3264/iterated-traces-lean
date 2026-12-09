import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20w

/-!
# Region 6f, Θ-half, Stage 3, part 20x — H3e (ii): the opening unfolded, its counit insertion moved to the pentagonator, the two demates

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-12-02; `CR_cs/P0_THETA_REGIONS.md` §1 H3). On the window
`cyclicShiftThetaHE₁` (Region6fT20w): the opening `hexRVar₁TensorLeft S R R' S'` is its three cells (the unit insertion `(S ⊗ a_{R',S',R}) ⊙ (S ⊗ a•_{R',S',R})`
after `S ⊗ b_{R,R'⊗S'}`, the counit insertion `(S ⊗ a•_{R,R',S'}) ⊙ (S ⊗ a_{R,R',S'})` before it, the split `tensorLeftIso₃₃ S (hexR R R' S')`); the
counit insertion is exchanged back to follow BRK-A's face 8, the pentagonator `π_{S,R,R',S'}` (pairs `cyclicShiftThetaHEPair1/2`, by
`whiskerIso_exchange_left_right`); then `cyclicShiftThetaHEThetaL` (π and the counit insertion: a frame on a segment ending with `S ⊗ a_{R,R',S'}`) is
its demate `cyclicShiftThetaHEPhiL` whiskered by that letter, and `cyclicShiftThetaHEThetaR` (Φ_S and the unit insertion: a frame on a segment
beginning with `S ⊗ a_{R',S',R}`) is that letter whiskered with its demate `cyclicShiftThetaHEPhiR` (`ThreeBlockCells/DemateTransparency`). Forms
`cyclicShiftThetaHE₂`–`₄`. Continued in Region6fT20y.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

def cyclicShiftThetaHEPair1X (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaH3dPhiS R R' S S' ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHEPair1 (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (cyclicShiftThetaHEPair1X R R' S S')) ≪≫ whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R R' S')).symm) _

/-- Exchange pair (after). -/
def cyclicShiftThetaHEPair1x (R R' S S' : B) := whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R R' S')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (cyclicShiftThetaHEPair1X R R' S S'))

theorem thetaHEPair1_eq (R R' S S' : B) : cyclicShiftThetaHEPair1 R R' S S' = cyclicShiftThetaHEPair1x R R' S S' :=
  whiskerIso_exchange_left_right _ _

def cyclicShiftThetaHE₂g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator S R R' S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (cyclicShiftThetaHEPair1 R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₁_eq_HE₂g (R R' S S' : B) : cyclicShiftThetaHE₁ R R' S S' = cyclicShiftThetaHE₂g R R' S S' := by
  unfold cyclicShiftThetaHE₁ cyclicShiftThetaHE₂g cyclicShiftThetaHEPair1 cyclicShiftThetaHEPair1X hexRVar₁TensorLeft varSrcLast varSrcFirst
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- H3e, step 2: the opening unfolded; the counit insertion before `S ⊗ b_{R,R'⊗S'}` exchanged before Φ_S and the unit insertion. -/
def cyclicShiftThetaHE₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator S R R' S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (cyclicShiftThetaHEPair1x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHE₂g_eq_HE₂ (R R' S S' : B) : cyclicShiftThetaHE₂g R R' S S' = cyclicShiftThetaHE₂ R R' S S' := by
  unfold cyclicShiftThetaHE₂g cyclicShiftThetaHE₂
  rw [thetaHEPair1_eq]

def cyclicShiftThetaHEPair2X (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R) R' S' ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (assocNat (braid R S) (𝟙 R') (𝟙 S')) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (tensorIdRight (braid R S) R' S') ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftThetaHEPair2 (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaHEPair2X R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc S R (R' ⊗ S')) ((whiskerLeftEquivCounit S (assocCounit R R' S')).symm))

/-- Exchange pair (after). -/
def cyclicShiftThetaHEPair2x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc S R (R' ⊗ S')) ((whiskerLeftEquivCounit S (assocCounit R R' S')).symm)) ≪≫ whiskerRightIso (cyclicShiftThetaHEPair2X R R' S S') _

theorem thetaHEPair2_eq (R R' S S' : B) : cyclicShiftThetaHEPair2 R R' S S' = cyclicShiftThetaHEPair2x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

def cyclicShiftThetaHE₃g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator S R R' S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHEPair2 R R' S S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (cyclicShiftThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₂_eq_HE₃g (R R' S S' : B) : cyclicShiftThetaHE₂ R R' S S' = cyclicShiftThetaHE₃g R R' S S' := by
  unfold cyclicShiftThetaHE₂ cyclicShiftThetaHE₃g cyclicShiftThetaHEPair2 cyclicShiftThetaHEPair2X cyclicShiftThetaHEPair1x cyclicShiftThetaHEPair1X
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- H3e, step 3: the counit insertion exchanged before face 9 and Φ_e: it follows the pentagonator. -/
def cyclicShiftThetaHE₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator S R R' S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaHEPair2x R R' S S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (cyclicShiftThetaH3dPhiS R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHE₃g_eq_HE₃ (R R' S S' : B) : cyclicShiftThetaHE₃g R R' S S' = cyclicShiftThetaHE₃ R R' S S' := by
  unfold cyclicShiftThetaHE₃g cyclicShiftThetaHE₃
  rw [thetaHEPair2_eq]

/-- Θ: a frame on a segment beginning with `(𝟙 S ⊗ₘ assoc R' S' R)`. -/
def cyclicShiftThetaHEThetaR (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    cyclicShiftThetaH3dPhiS R R' S S' ≪⊗≫
    whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- The demate of `cyclicShiftThetaHEThetaR` along `(𝟙 S ⊗ₘ assoc R' S' R)`: the frame on the letters after it. -/
def cyclicShiftThetaHEPhiR (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      (𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R :=
  demateLeft (whiskerLeftEquivCounit S (assocCounit R' S' R)) (cyclicShiftThetaHEThetaR R R' S S')

theorem thetaHEThetaR_eq (R R' S S' : B) :
    cyclicShiftThetaHEThetaR R R' S S' = whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' S' R)) (cyclicShiftThetaHEPhiR R R' S S') :=
  (whiskerLeftIso_demateLeft (whiskerLeftEquivUnit S (assocUnit R' S' R)) (whiskerLeftEquivCounit S (assocCounit R' S' R)) (whiskerLeftEquiv_assocUnit_assocCounit_left S R' S' R) _).symm

/-- Θ: a frame on a segment ending with `(𝟙 S ⊗ₘ assoc R R' S')`. -/
def cyclicShiftThetaHEThetaL (R R' S S' : B) :
    ((assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≅
      (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') :=
  Iso.refl _ ≪⊗≫
    pentagonator S R R' S' ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S')) ((whiskerLeftEquivCounit S (assocCounit R R' S')).symm) ≪⊗≫
    Iso.refl _

/-- The demate of `cyclicShiftThetaHEThetaL` along `(𝟙 S ⊗ₘ assoc R R' S')`: the frame on the letters before it. -/
def cyclicShiftThetaHEPhiL (R R' S S' : B) :
    (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S' ≅
      assoc (S ⊗ R) R' S' ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') :=
  demateRight (whiskerLeftEquivUnit S (assocUnit R R' S')) (cyclicShiftThetaHEThetaL R R' S S')

theorem thetaHEThetaL_eq (R R' S S' : B) :
    cyclicShiftThetaHEThetaL R R' S S' = whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ assoc R R' S')) :=
  (whiskerRightIso_demateRight (whiskerLeftEquivUnit S (assocUnit R R' S')) (whiskerLeftEquivCounit S (assocCounit R R' S')) (whiskerLeftEquiv_assocUnit_assocCounit_left S R R' S') _).symm

def cyclicShiftThetaHE₄g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaHEThetaL R R' S S') ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (cyclicShiftThetaHEThetaR R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
theorem thetaHE₃_eq_HE₄g (R R' S S' : B) : cyclicShiftThetaHE₃ R R' S S' = cyclicShiftThetaHE₄g R R' S S' := by
  unfold cyclicShiftThetaHE₃ cyclicShiftThetaHE₄g cyclicShiftThetaHEThetaL cyclicShiftThetaHEPair2x cyclicShiftThetaHEPair2X cyclicShiftThetaHEThetaR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- H3e, step 4: the two frames around the merge as demates whiskered by the letters `S ⊗ a_{R,R',S'}`, `S ⊗ a_{R',S',R}`. -/
def cyclicShiftThetaHE₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R R') ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅
      assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ assoc S R (S' ⊗ R') ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (𝟙 S) (braid R R') (𝟙 S')) ((𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc S R R' ⊗ₘ 𝟙 S') ≫ assoc S (R ⊗ R') S') (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R R' S')).symm) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ ((braid R S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (cyclicShiftThetaHEPhiL R R' S S') ((𝟙 S ⊗ₘ assoc R R' S'))) ((𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (assocNat (braid R S) (𝟙 R') (𝟙 S')) (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ S) R' S') (whiskerRightIso (tensorIdRight (braid R S) R' S') (assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaH3dPhiE R R' S S') ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S')) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ braid R (R' ⊗ S'))) (whiskerLeftIso ((𝟙 S ⊗ₘ assoc R' S' R)) (cyclicShiftThetaHEPhiR R R' S S')) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R R' S')) (whiskerRightIso (tensorLeftIso₃₃ S (hexR R R' S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S')) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirror R R' S')) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ assocInv R S' R')) (whiskerRightIso ((tensorLeftIso₃₃ S (hexR R S' R')).symm) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S'))) (whiskerRightIso (whiskerLeftEquivCounit S (assocCounit R S' R')) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ assoc S R (R' ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R' R)).symm) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (R' ⊗ S') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm) ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ assocInv S (S' ⊗ R') R)) ≪⊗≫
    Iso.refl _

theorem thetaHE₄g_eq_HE₄ (R R' S S' : B) : cyclicShiftThetaHE₄g R R' S S' = cyclicShiftThetaHE₄ R R' S S' := by
  unfold cyclicShiftThetaHE₄g cyclicShiftThetaHE₄
  rw [thetaHEThetaR_eq, thetaHEThetaL_eq]

end BraidedMonoidalBicategory
end Cattrace
