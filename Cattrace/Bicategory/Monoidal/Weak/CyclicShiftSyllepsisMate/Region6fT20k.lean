import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20j

/-!
# Region 6f, Θ-half, Stage 3, part 20k — H2 (FN#1): the first letter slide and the kill `ν_{S',R'}` by BRK-N's other route

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` §1 H2 = FN#1). On the segment
`(R ⊗ (S ⊗ b_{S',R'})) ⊙ b_{R,S⊗(R'⊗S')} ⊙ ((S ⊗ b_{R',S'}) ⊗ R) ≅ b_{R,S⊗(S'⊗R')}` of the head (the H1 form `cyclicShiftThetaLRest₉`, Region6fT20h, cells 2 and 4):
* `Γ = cyclicShiftThetaFN1L`: the first letter slide `(slideWhiskerLeftFreeBreenI R S R' S')⁻¹` (Region6fT20e) then the nested kill
  `ν_{S',R'}` under `R ⊗ (S ⊗ −)` — in the elementary model `YB(R;R',S')@3, F@2, K(S',R')@1` (the far move `braidInterchange R R' S S'` of
  BRK-N's RIGHT route, then the kill);
* `Γ' = cyclicShiftThetaFN1R`: the same prefix `cyclicShiftThetaFN1Pre` (frame and opening cells of the slide) and the tail `cyclicShiftThetaFN1TR` — the letter
  `b_{S',R'}` carried through `a•` by `(a•)_{(U_R,U_S,b_{S',R'})}`, the unit constraints `tensorIdLeft`, BRK-N's LEFT route
  (`(braidInterchange R S' S R')⁻¹` then `ν_{S',R'}` under `(S ⊗ R) ⊗ −`), the closing `hexR`, the frames — in the elementary model `F@1⁻¹` (the far move of `D₀`
  undone) then `K(S',R')@2`.
`thetaFN1_eq : Γ = Γ'`: `Γ = Pre ≪≫ TL` (coherence), `braid_kill_through_interchange_right_eq S' R' R S` on the tail (`TR = TR'`), the two tails
regrouped to the far move, the closing and the frame followed by `Λ_Γ` resp. `Λ_Γ'''` (four exchanges `whiskerIso_exchange_left_right`), and the core
`Λ_Γ = Λ_Γ'''` (`thetaFN1_lamL_eq_lamR`): the mate relation (M) `assocInvNat_symm_counit_eq` (Region6fT20j), one exchange, SL-L
`whiskerLeftEquivCounit_nested_eq R S (syllepsis S' R')` (Region6fT20f), two cancellations of unit constraints and two exchanges. No tetrahedron.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Γ: the first letter slide of the head followed by the kill `ν_{S',R'}`. -/
def cyclicShiftThetaFN1L (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (slideWhiskerLeftFreeBreenI R S R' S').symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- The common prefix: the slide's frame and the opening cells of `(slideWhiskerLeftHexRBreenI R S R' S')⁻¹` up to the far move. -/
def cyclicShiftThetaFN1Pre (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')).symm (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (assoc R S (R' ⊗ S')) ≫ braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) (assocUnit S (S' ⊗ R') R) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (assoc R S (R' ⊗ S')) ≫ braid R (S ⊗ (R' ⊗ S'))) (whiskerRightIso (assocNat (𝟙 S) (braid R' S') (𝟙 R)) (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (hexR R S (R' ⊗ S')) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ (assoc S R (R' ⊗ S'))) (whiskerRightIso (whiskerNatLeft (𝟙 S) (braidNatSndViaBreen R R' S')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (assocNat (𝟙 S) (𝟙 R) (braid R' S')).symm ((𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    Iso.refl _

/-- Γ's tail after the prefix: the far move with its unit constraints, the closing `hexR`, the letter back under `a`, the frames, the nested kill. -/
def cyclicShiftThetaFN1TL (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid R' S')) (braid R (S ⊗ (S' ⊗ R')) ≫ (assoc S (S' ⊗ R') R) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (assoc R S (R' ⊗ S')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ braid R (S ⊗ (S' ⊗ R'))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ braid R (S ⊗ (S' ⊗ R')))) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Γ''s tail: the carry of `b_{S',R'}` through `a•`, the unit constraints, BRK-N's LEFT route (literally), the closing `hexR`, the frames. -/
def cyclicShiftThetaFN1TR (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso
      (Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange R S' S R').symm (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≪⊗≫
        whiskerLeftIso (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) (whiskerLeftEquivCounit (S ⊗ R) (syllepsis S' R')) ≪⊗≫ Iso.refl _ :
        (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≅ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')))
      ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (assoc R S (S' ⊗ R')) ≫ braid R (S ⊗ (S' ⊗ R'))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Γ' := the prefix then the LEFT-route tail. -/
def cyclicShiftThetaFN1R (R R' S S' : B) : (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ braid R (S ⊗ (S' ⊗ R')) :=
  cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TR R R' S S'

/-- Γ''s tail with BRK-N applied: the RIGHT route. -/
def cyclicShiftThetaFN1TR' (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ braid R (S ⊗ (S' ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (R ⊗ S) ⊗ₘ braid S' R') (braidInterchange R R' S S') ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≪⊗≫ Iso.refl _ :
        (𝟙 (R ⊗ S) ⊗ₘ braid S' R') ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≅ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')))
      ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (assoc R S (S' ⊗ R')) ≫ braid R (S ⊗ (S' ⊗ R'))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem thetaFN1TR_eq_TR' (R R' S S' : B) : cyclicShiftThetaFN1TR R R' S S' = cyclicShiftThetaFN1TR' R R' S S' := by
  unfold cyclicShiftThetaFN1TR cyclicShiftThetaFN1TR'
  rw [braid_kill_through_interchange_right_eq]

set_option maxHeartbeats 2000000 in
/-- Γ split: the common prefix, then its tail. -/
theorem thetaFN1L_eq_pre_TL (R R' S S' : B) :
    cyclicShiftThetaFN1L R R' S S' = cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TL R R' S S' := by
  unfold cyclicShiftThetaFN1L cyclicShiftThetaFN1Pre cyclicShiftThetaFN1TL slideWhiskerLeftFreeBreenI slideWhiskerLeftHexRBreenI
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Λ_Γ: the unit constraint back, `a_{(U_R,U_S,b_{R',S'})}`, `ε^a₁`, the nested kill. -/
def cyclicShiftThetaFN1LamL (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (assocNat (𝟙 R) (𝟙 S) (braid R' S')) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')) (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) ≪⊗≫
    (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) ≪⊗≫
    Iso.refl _

/-- Λ_Γ''': the carry `(a•)_{(U_R,U_S,b_{S',R'})}`, the unit constraint, the block kill, `ε^a₂`. -/
def cyclicShiftThetaFN1LamR (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- TL with the first exchange pair exposed (`tIL⁻¹` and the closing `hexR`). -/
def cyclicShiftThetaFN1TLa (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R'))) ≫ (assocInv S (S' ⊗ R') R)) ≪≫
      whiskerLeftIso ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid R' S')) ((braid R (S ⊗ (S' ⊗ R'))) ≫ (assoc S (S' ⊗ R') R) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (assoc R S (R' ⊗ S')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (braid R (S ⊗ (S' ⊗ R'))))) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TL after the first exchange. -/
def cyclicShiftThetaFN1TLb (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerLeftIso (𝟙 (R ⊗ S) ⊗ₘ braid R' S') (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪≫
      whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (((assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R'))) ≫ (assoc S (S' ⊗ R') R)) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S) (braid R' S')) ((braid R (S ⊗ (S' ⊗ R'))) ≫ (assoc S (S' ⊗ R') R) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (assoc R S (R' ⊗ S')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (braid R (S ⊗ (S' ⊗ R'))))) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TL with the second exchange pair exposed (`tIL⁻¹ ; a_{(U,U,b)}` and the frame). -/
def cyclicShiftThetaFN1TLc (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R')) ≪⊗≫ assocNat (𝟙 R) (𝟙 S) (braid R' S') ≪⊗≫ Iso.refl _ :
        (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ (assoc R S (R' ⊗ S')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) ((braid R (S ⊗ (S' ⊗ R'))) ≫ ((assoc S (S' ⊗ R') R) ≫ (assocInv S (S' ⊗ R') R))) ≪≫
      whiskerLeftIso ((assoc R S (R' ⊗ S')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) (whiskerLeftIso (braid R (S ⊗ (S' ⊗ R'))) (assocUnit S (S' ⊗ R') R).symm)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (braid R (S ⊗ (S' ⊗ R'))))) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TL after the second exchange. -/
def cyclicShiftThetaFN1TLd (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerLeftIso ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) (whiskerLeftIso (braid R (S ⊗ (S' ⊗ R'))) (assocUnit S (S' ⊗ R') R).symm) ≪≫
      whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R')) ≪⊗≫ assocNat (𝟙 R) (𝟙 S) (braid R' S') ≪⊗≫ Iso.refl _ :
        (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ (assoc R S (R' ⊗ S')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) ((braid R (S ⊗ (S' ⊗ R'))) ≫ 𝟙 _)) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocCounit R S (R' ⊗ S')) ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (braid R (S ⊗ (S' ⊗ R'))))) ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- G₄: the far move, the closing, the frame, then Λ_Γ. -/
def cyclicShiftThetaFN1G₄T (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFN1LamL R R' S S') (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TR' with the first exchange pair exposed (the carry with its unit constraint, and the far move with its). -/
def cyclicShiftThetaFN1TRa (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R') ≪≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R'))) ((braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪≫ whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid S' R')) (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
        whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫ Iso.refl _ :
        (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TR' after the first exchange. -/
def cyclicShiftThetaFN1TRb (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    (whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
        whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫ Iso.refl _ :
        (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪≫ whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R') ≪≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R'))) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ (assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TR' with the second exchange pair exposed (carry, constraint, kill; closing and frame). -/
def cyclicShiftThetaFN1TRc (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
        whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫ Iso.refl _ :
        (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫
    (whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R') ≪≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R'))) (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≪⊗≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) ≪⊗≫ Iso.refl _ :
        (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≅ (assocInv R S (S' ⊗ R'))) ((braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R) ≪⊗≫ whiskerLeftIso ((assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫ Iso.refl _ :
        (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R'))))) ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- TR' after the second exchange. -/
def cyclicShiftThetaFN1TRd (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
        whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫ Iso.refl _ :
        (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R)) ≪⊗≫
    (whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S')) (Iso.refl _ ≪⊗≫ whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R) ≪⊗≫ whiskerLeftIso ((assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫ Iso.refl _ :
        (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) ≪≫ whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R') ≪≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (tensorIdLeft R S (braid S' R'))) (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≪⊗≫ whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) ≪⊗≫ Iso.refl _ :
        (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≅ (assocInv R S (S' ⊗ R'))) ((assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R'))))) ≪⊗≫
    whiskerRightIso (assocCounit R S (S' ⊗ R')) (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- G₅: the far move, the closing, the frame, then Λ_Γ'''. -/
def cyclicShiftThetaFN1G₅T (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ 𝟙 R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) ≅ (braid R (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (braid R S ⊗ₘ 𝟙 (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft S R (braid R' S')) ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (braidInterchange R R' S S') ((assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R))) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S')) (whiskerRightIso (hexR R S (S' ⊗ R')).symm (assocInv S (S' ⊗ R') R)) ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≫ (braid R (S ⊗ (S' ⊗ R')))) (assocUnit S (S' ⊗ R') R).symm ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFN1LamR R R' S S') (braid R (S ⊗ (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 2000000 in
theorem thetaFN1TL_eq_TLa (R R' S S' : B) : cyclicShiftThetaFN1TL R R' S S' = cyclicShiftThetaFN1TLa R R' S S' := by
  unfold cyclicShiftThetaFN1TL cyclicShiftThetaFN1TLa
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaFN1TLa_eq_TLb (R R' S S' : B) : cyclicShiftThetaFN1TLa R R' S S' = cyclicShiftThetaFN1TLb R R' S S' := by
  unfold cyclicShiftThetaFN1TLa cyclicShiftThetaFN1TLb
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem thetaFN1TLb_eq_TLc (R R' S S' : B) : cyclicShiftThetaFN1TLb R R' S S' = cyclicShiftThetaFN1TLc R R' S S' := by
  unfold cyclicShiftThetaFN1TLb cyclicShiftThetaFN1TLc
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaFN1TLc_eq_TLd (R R' S S' : B) : cyclicShiftThetaFN1TLc R R' S S' = cyclicShiftThetaFN1TLd R R' S S' := by
  unfold cyclicShiftThetaFN1TLc cyclicShiftThetaFN1TLd
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem thetaFN1TLd_eq_G₄T (R R' S S' : B) : cyclicShiftThetaFN1TLd R R' S S' = cyclicShiftThetaFN1G₄T R R' S S' := by
  unfold cyclicShiftThetaFN1TLd cyclicShiftThetaFN1G₄T cyclicShiftThetaFN1LamL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

set_option maxHeartbeats 2000000 in
theorem thetaFN1TR'_eq_TRa (R R' S S' : B) : cyclicShiftThetaFN1TR' R R' S S' = cyclicShiftThetaFN1TRa R R' S S' := by
  unfold cyclicShiftThetaFN1TR' cyclicShiftThetaFN1TRa
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaFN1TRa_eq_TRb (R R' S S' : B) : cyclicShiftThetaFN1TRa R R' S S' = cyclicShiftThetaFN1TRb R R' S S' := by
  unfold cyclicShiftThetaFN1TRa cyclicShiftThetaFN1TRb
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem thetaFN1TRb_eq_TRc (R R' S S' : B) : cyclicShiftThetaFN1TRb R R' S S' = cyclicShiftThetaFN1TRc R R' S S' := by
  unfold cyclicShiftThetaFN1TRb cyclicShiftThetaFN1TRc
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem thetaFN1TRc_eq_TRd (R R' S S' : B) : cyclicShiftThetaFN1TRc R R' S S' = cyclicShiftThetaFN1TRd R R' S S' := by
  unfold cyclicShiftThetaFN1TRc cyclicShiftThetaFN1TRd
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem thetaFN1TRd_eq_G₅T (R R' S S' : B) : cyclicShiftThetaFN1TRd R R' S S' = cyclicShiftThetaFN1G₅T R R' S S' := by
  unfold cyclicShiftThetaFN1TRd cyclicShiftThetaFN1G₅T cyclicShiftThetaFN1LamR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Λ_Γ with the middle as `assocNatCounitCell`. -/
def cyclicShiftThetaFN1Lam₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (assocNatCounitCell R S (braid R' S')) ≪⊗≫
    (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) ≪⊗≫
    Iso.refl _

/-- Λ_Γ after (M). -/
def cyclicShiftThetaFN1Lam₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid R' S')).symm (assoc R S (S' ⊗ R')) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) (assocCounit R S (S' ⊗ R')) ≪≫ ρ_ _) ≪⊗≫
    (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) ≪⊗≫
    Iso.refl _

/-- Λ_Γ with the pair `ε^a₂ ; ν` exposed. -/
def cyclicShiftThetaFN1Lam₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    (whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) (assocCounit R S (S' ⊗ R')) ≪≫ whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (𝟙 _)) ≪⊗≫
    Iso.refl _

/-- Λ_Γ after the exchange. -/
def cyclicShiftThetaFN1Lam₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    (whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) ((assocInv R S (S' ⊗ R')) ≫ (assoc R S (S' ⊗ R'))) ≪≫ whiskerLeftIso (𝟙 _) (assocCounit R S (S' ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- Λ_Γ with `(ν ▷ a•) ; λ` exposed for SL-L. -/
def cyclicShiftThetaFN1Lam₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (assocInv R S (S' ⊗ R')) ≪≫ λ_ (assocInv R S (S' ⊗ R'))) (assoc R S (S' ⊗ R')) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ after SL-L. -/
def cyclicShiftThetaFN1Lam₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (assocInvNat (𝟙 R) (𝟙 S) (braid R' S')) ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≪⊗≫
        whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≪≫ whiskerLeftIso (𝟙 (R ⊗ S) ⊗ₘ braid S' R') (tensorIdLeft R S (braid R' S'))) ≪⊗≫
        whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) ≪⊗≫ Iso.refl _ : ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) ≫ (assocInv R S (S' ⊗ R')) ≅ (assocInv R S (S' ⊗ R'))) (assoc R S (S' ⊗ R')) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ regrouped: the cancelling pair `(L₄ ◁ a•_{(U,U,b))⁻¹ ; L₄ ◁ a•_{(U,U,b)}` exposed. -/
def cyclicShiftThetaFN1Lam₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso ((whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (assocInvNat (𝟙 R) (𝟙 S) (braid R' S'))).symm ≪≫ whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) (assocInvNat (𝟙 R) (𝟙 S) (braid R' S'))) (assoc R S (S' ⊗ R')) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerLeftIso (𝟙 (R ⊗ S) ⊗ₘ braid S' R') (whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ with the pair cancelled; the constraint `tIL` and its inverse separated by the carry and its constraint. -/
def cyclicShiftThetaFN1Lam₈ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerLeftIso (𝟙 (R ⊗ S) ⊗ₘ braid S' R') (whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ with the pair `tIL_{S',R'} ▷ ; IbL ◁ tIL_{R',S'}` exposed under `a•₂`. -/
def cyclicShiftThetaFN1Lam₉ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪≫ whiskerLeftIso (𝟙 (R ⊗ S) ⊗ₘ braid S' R') (whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ after that exchange. -/
def cyclicShiftThetaFN1Lam₁₀ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerLeftIso ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid S' R') (whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R'))) ≪≫ whiskerRightIso (tensorIdLeft R S (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ with the pair `carry ▷ ; (a•₂ ≫ UbL) ◁ tIL` exposed. -/
def cyclicShiftThetaFN1Lam₁₁ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    (whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) (((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪≫ whiskerLeftIso ((assocInv R S (S' ⊗ R')) ≫ ((𝟙 R ⊗ₘ 𝟙 S) ⊗ₘ braid S' R')) (whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ after that exchange: `tIL⁻¹ ; tIL` adjacent in front. -/
def cyclicShiftThetaFN1Lam₁₂ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R'))) ≪⊗≫
    (whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R'))) ≪≫ whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

/-- Λ_Γ with the cancelling pair `tIL⁻¹ ; tIL` exposed. -/
def cyclicShiftThetaFN1Lam₁₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S')) ≫ (𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')) ≅ 𝟙 (R ⊗ (S ⊗ (S' ⊗ R'))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (assocInv R S (R' ⊗ S'))) (whiskerRightIso (tensorIdLeft R S (braid R' S')).symm (assoc R S (S' ⊗ R')) ≪≫ whiskerRightIso (tensorIdLeft R S (braid R' S')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (𝟙 S) (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (tensorIdLeft R S (braid S' R')) ((𝟙 (R ⊗ S) ⊗ₘ braid R' S') ≫ (assoc R S (S' ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv R S (S' ⊗ R')) (whiskerRightIso (whiskerLeftEquivCounit (R ⊗ S) (syllepsis S' R')) (assoc R S (S' ⊗ R'))) ≪⊗≫
    assocCounit R S (S' ⊗ R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 2000000 in
theorem lam_eq₁ (R R' S S' : B) : cyclicShiftThetaFN1LamL R R' S S' = cyclicShiftThetaFN1Lam₁ R R' S S' := by
  unfold cyclicShiftThetaFN1LamL cyclicShiftThetaFN1Lam₁ assocNatCounitCell
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lam_eq₂ (R R' S S' : B) : cyclicShiftThetaFN1Lam₁ R R' S S' = cyclicShiftThetaFN1Lam₂ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₁ cyclicShiftThetaFN1Lam₂
  rw [← assocInvNat_symm_counit_eq]

set_option maxHeartbeats 2000000 in
theorem lam_eq₃ (R R' S S' : B) : cyclicShiftThetaFN1Lam₂ R R' S S' = cyclicShiftThetaFN1Lam₃ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₂ cyclicShiftThetaFN1Lam₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lam_eq₄ (R R' S S' : B) : cyclicShiftThetaFN1Lam₃ R R' S S' = cyclicShiftThetaFN1Lam₄ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₃ cyclicShiftThetaFN1Lam₄
  rw [whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem lam_eq₅ (R R' S S' : B) : cyclicShiftThetaFN1Lam₄ R R' S S' = cyclicShiftThetaFN1Lam₅ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₄ cyclicShiftThetaFN1Lam₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lam_eq₆ (R R' S S' : B) : cyclicShiftThetaFN1Lam₅ R R' S S' = cyclicShiftThetaFN1Lam₆ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₅ cyclicShiftThetaFN1Lam₆
  rw [whiskerLeftEquivCounit_nested_eq]

set_option maxHeartbeats 2000000 in
theorem lam_eq₇ (R R' S S' : B) : cyclicShiftThetaFN1Lam₆ R R' S S' = cyclicShiftThetaFN1Lam₇ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₆ cyclicShiftThetaFN1Lam₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
  bicategory

theorem lam_eq₈ (R R' S S' : B) : cyclicShiftThetaFN1Lam₇ R R' S S' = cyclicShiftThetaFN1Lam₈ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₇ cyclicShiftThetaFN1Lam₈
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerLeft_inv_hom, id_whiskerRight]
  bicategory

set_option maxHeartbeats 2000000 in
theorem lam_eq₉ (R R' S S' : B) : cyclicShiftThetaFN1Lam₈ R R' S S' = cyclicShiftThetaFN1Lam₉ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₈ cyclicShiftThetaFN1Lam₉
  apply Iso.ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lam_eq₁₀ (R R' S S' : B) : cyclicShiftThetaFN1Lam₉ R R' S S' = cyclicShiftThetaFN1Lam₁₀ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₉ cyclicShiftThetaFN1Lam₁₀
  rw [whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem lam_eq₁₁ (R R' S S' : B) : cyclicShiftThetaFN1Lam₁₀ R R' S S' = cyclicShiftThetaFN1Lam₁₁ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₁₀ cyclicShiftThetaFN1Lam₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lam_eq₁₂ (R R' S S' : B) : cyclicShiftThetaFN1Lam₁₁ R R' S S' = cyclicShiftThetaFN1Lam₁₂ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₁₁ cyclicShiftThetaFN1Lam₁₂
  rw [← whiskerIso_exchange_left_right]

set_option maxHeartbeats 2000000 in
theorem lam_eq₁₃ (R R' S S' : B) : cyclicShiftThetaFN1Lam₁₂ R R' S S' = cyclicShiftThetaFN1Lam₁₃ R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₁₂ cyclicShiftThetaFN1Lam₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem lam_eq₁₄ (R R' S S' : B) : cyclicShiftThetaFN1Lam₁₃ R R' S S' = cyclicShiftThetaFN1LamR R R' S S' := by
  unfold cyclicShiftThetaFN1Lam₁₃ cyclicShiftThetaFN1LamR
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, inv_hom_whiskerRight, whiskerLeft_id, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

theorem thetaFN1_lamL_eq_lamR (R R' S S' : B) : cyclicShiftThetaFN1LamL R R' S S' = cyclicShiftThetaFN1LamR R R' S S' := by
  rw [lam_eq₁, lam_eq₂, lam_eq₃, lam_eq₄, lam_eq₅, lam_eq₆, lam_eq₇, lam_eq₈, lam_eq₉, lam_eq₁₀, lam_eq₁₁, lam_eq₁₂, lam_eq₁₃, lam_eq₁₄]

theorem thetaFN1TL_eq_TR' (R R' S S' : B) : cyclicShiftThetaFN1TL R R' S S' = cyclicShiftThetaFN1TR' R R' S S' := by
  rw [thetaFN1TL_eq_TLa, thetaFN1TLa_eq_TLb, thetaFN1TLb_eq_TLc, thetaFN1TLc_eq_TLd, thetaFN1TLd_eq_G₄T,
    thetaFN1TR'_eq_TRa, thetaFN1TRa_eq_TRb, thetaFN1TRb_eq_TRc, thetaFN1TRc_eq_TRd, thetaFN1TRd_eq_G₅T]
  unfold cyclicShiftThetaFN1G₄T cyclicShiftThetaFN1G₅T
  rw [thetaFN1_lamL_eq_lamR]

/-- **H2 (FN#1).** Γ = Γ'. -/
theorem thetaFN1_eq (R R' S S' : B) : cyclicShiftThetaFN1L R R' S S' = cyclicShiftThetaFN1R R R' S S' := by
  rw [thetaFN1L_eq_pre_TL, thetaFN1TL_eq_TR']
  unfold cyclicShiftThetaFN1R
  rw [thetaFN1TR_eq_TR']

end BraidedMonoidalBicategory
end Cattrace
