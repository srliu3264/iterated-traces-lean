import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20q

/-!
# Region 6f, Θ-half, Stage 3, part 20r — H3c (iii): the counit insertion moved to `MidFrame`; the demates Φ and Φ_m

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; `CR_cs/P0_THETA_REGIONS.md` §1 H3). From `P₅` (Region6fT20q): the
counit insertion `G1` of `L3Slide` is exchanged back past `blockBraidHalfLBackTail` and `cyclicShiftThetaFrontFrame` to meet
`cyclicShiftThetaMidFrame` (`P₆`, `P₇`; the exchange pairs are the named cells `cyclicShiftThetaH3Pair1/2`, `thetaH3Pair1/2_eq`); `MidFrame` followed by
the insertion is `cyclicShiftThetaMidFrameDemate` (Φ, its `varSrcLast`) whiskered by `a_{R,S,R'} ⊗ S'` (`thetaMidFrame_counit_eq`, by
`whiskerRightIso_varSrcLast_eq` of DemateTransparency; `P₈`); `HalfLBackTail`, Ψ' and BRK-A's faces 3–4 on the segment after `b_{R,S⊗R'} ⊗ S'` are
`cyclicShiftThetaH3ThetaM`, which is its two leading letters whiskered with the demate `cyclicShiftThetaH3PhiM` (`thetaH3ThetaM_eq`, by
`whiskerLeftIso_demateLeft` twice; `P₈b`). Continued in Region6fT20s.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Exchange pair 1 of H3c (before). -/
def cyclicShiftThetaH3Pair1 (R R' S S' : B) := whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerLeftIso (𝟙 _) (whiskerLeftIso ((braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)))) ≪≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ 𝟙 _ ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)))

/-- Exchange pair 1 of H3c (after). -/
def cyclicShiftThetaH3Pair1x (R R' S S' : B) := whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ ((assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) (whiskerLeftIso ((braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)))))

theorem thetaH3Pair1_eq (R R' S S' : B) : cyclicShiftThetaH3Pair1 R R' S S' = cyclicShiftThetaH3Pair1x R R' S S' := by
  unfold cyclicShiftThetaH3Pair1 cyclicShiftThetaH3Pair1x
  exact congrArg (whiskerLeftIso _) (whiskerIso_exchange_left_right _ _)

/-- `HalfLBackTail` and `G1`: the two cells gathered as an exchange pair. -/
def cyclicShiftThetaHeadP₅a (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S')) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaH3Pair1 R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
theorem thetaHeadP₅_eqP₅a (R R' S S' : B) : cyclicShiftThetaHeadP₅ R R' S S' = cyclicShiftThetaHeadP₅a R R' S S' := by
  unfold cyclicShiftThetaHeadP₅ cyclicShiftThetaHeadP₅a cyclicShiftThetaH3Pair1
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `HalfLBackTail` and `G1`: the pair exchanged. -/
def cyclicShiftThetaHeadP₅b (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S')) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaH3Pair1x R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHeadP₅a_eqP₅b (R R' S S' : B) : cyclicShiftThetaHeadP₅a R R' S S' = cyclicShiftThetaHeadP₅b R R' S S' := by
  unfold cyclicShiftThetaHeadP₅a cyclicShiftThetaHeadP₅b
  rw [thetaH3Pair1_eq]

/-- P₅ with `G1` before `HalfLBackTail`. -/
def cyclicShiftThetaHeadP₆ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S')) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
theorem thetaHeadP₅b_eq_P₆ (R R' S S' : B) : cyclicShiftThetaHeadP₅b R R' S S' = cyclicShiftThetaHeadP₆ R R' S S' := by
  unfold cyclicShiftThetaHeadP₅b cyclicShiftThetaHeadP₆ cyclicShiftThetaH3Pair1x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Exchange pair 2 of H3c (before). -/
def cyclicShiftThetaH3Pair2 (R R' S S' : B) := whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') (((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') ≫ 𝟙 _ ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪≫ whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))))

/-- Exchange pair 2 of H3c (after). -/
def cyclicShiftThetaH3Pair2x (R R' S S' : B) := whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R') (whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S R') S').symm ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)))) ≪≫ whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') (((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') ≫ ((assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S')) ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))

theorem thetaH3Pair2_eq (R R' S S' : B) : cyclicShiftThetaH3Pair2 R R' S S' = cyclicShiftThetaH3Pair2x R R' S S' := by
  unfold cyclicShiftThetaH3Pair2 cyclicShiftThetaH3Pair2x
  exact (whiskerIso_exchange_left_right _ _).symm

/-- `FrontFrame` and `G1`: the two cells gathered as an exchange pair. -/
def cyclicShiftThetaHeadP₆a (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaH3Pair2 R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
theorem thetaHeadP₆_eqP₆a (R R' S S' : B) : cyclicShiftThetaHeadP₆ R R' S S' = cyclicShiftThetaHeadP₆a R R' S S' := by
  unfold cyclicShiftThetaHeadP₆ cyclicShiftThetaHeadP₆a cyclicShiftThetaH3Pair2
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `FrontFrame` and `G1`: the pair exchanged. -/
def cyclicShiftThetaHeadP₆b (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaH3Pair2x R R' S S' ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHeadP₆a_eqP₆b (R R' S S' : B) : cyclicShiftThetaHeadP₆a R R' S S' = cyclicShiftThetaHeadP₆b R R' S S' := by
  unfold cyclicShiftThetaHeadP₆a cyclicShiftThetaHeadP₆b
  rw [thetaH3Pair2_eq]

/-- P₆ with `G1` right after `MidFrame`. -/
def cyclicShiftThetaHeadP₇ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')))
      (whiskerRightIso (cyclicShiftThetaMidFrame R R' S S') ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S R') S').symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
theorem thetaHeadP₆b_eq_P₇ (R R' S S' : B) : cyclicShiftThetaHeadP₆b R R' S S' = cyclicShiftThetaHeadP₇ R R' S S' := by
  unfold cyclicShiftThetaHeadP₆b cyclicShiftThetaHeadP₇ cyclicShiftThetaH3Pair2x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The demate of `cyclicShiftThetaMidFrame` along `a_{R,S,R'} ⊗ S'`: the frame Φ of H3c on the letters before it. -/
def cyclicShiftThetaMidFrameDemate (R R' S S' : B) :
    assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S' ≅ ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') ≫ (assocInv R S R' ⊗ₘ 𝟙 S') :=
  varSrcLast (whiskerRightEquivUnit (assocUnit R S R') S') (α_ _ _ _ ≪≫ cyclicShiftThetaMidFrame R R' S S')

/-- `MidFrame` followed by the counit insertion of `(a• ⊗ S') ⊙ (a ⊗ S')` is Φ whiskered by `a_{R,S,R'} ⊗ S'`. -/
theorem thetaMidFrame_counit_eq (R R' S S' : B) :
    whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') ((assoc R S R' ⊗ₘ 𝟙 S')) =
      (α_ _ _ _ ≪≫ cyclicShiftThetaMidFrame R R' S S') ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightEquivCounit (assocCounit R S R') S').symm ≪≫ (α_ _ _ _).symm :=
  whiskerRightIso_varSrcLast_eq (whiskerRightEquivUnit (assocUnit R S R') S') (whiskerRightEquivCounit (assocCounit R S R') S')
    (whiskerRightEquiv_assocUnit_assocCounit_left R S R' S') _

/-- Exchange pair M of H3c (before). -/
def cyclicShiftThetaH3PairM (R R' S S' : B) := whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso ((α_ _ _ _ ≪≫ cyclicShiftThetaMidFrame R R' S S') ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso ((𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S') (whiskerRightEquivCounit (assocCounit R S R') S').symm ≪≫ (α_ _ _ _).symm) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)))

/-- Exchange pair M of H3c (after). -/
def cyclicShiftThetaH3PairMx (R R' S S' : B) := whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') ((assoc R S R' ⊗ₘ 𝟙 S'))) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)))

theorem thetaH3PairM_eq (R R' S S' : B) : cyclicShiftThetaH3PairM R R' S S' = cyclicShiftThetaH3PairMx R R' S S' := by
  unfold cyclicShiftThetaH3PairM cyclicShiftThetaH3PairMx
  exact congrArg (fun z => whiskerLeftIso _ (whiskerRightIso z _)) (thetaMidFrame_counit_eq R R' S S').symm

/-- P₇ with `MidFrame` and `G1` gathered. -/
def cyclicShiftThetaHeadP₇a (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    cyclicShiftThetaH3PairM R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
theorem thetaHeadP₇_eq₇a (R R' S S' : B) : cyclicShiftThetaHeadP₇ R R' S S' = cyclicShiftThetaHeadP₇a R R' S S' := by
  unfold cyclicShiftThetaHeadP₇ cyclicShiftThetaHeadP₇a cyclicShiftThetaH3PairM
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- P₇ with `MidFrame ; G1` as Φ ▷ (a_{R,S,R'} ⊗ S'). -/
def cyclicShiftThetaHeadP₈ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') ((assoc R S R' ⊗ₘ 𝟙 S'))) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S')) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailA R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHeadP₇a_eq₈ (R R' S S' : B) : cyclicShiftThetaHeadP₇a R R' S S' = cyclicShiftThetaHeadP₈ R R' S S' := by
  unfold cyclicShiftThetaHeadP₇a cyclicShiftThetaHeadP₈
  rw [thetaH3PairM_eq]
  unfold cyclicShiftThetaH3PairMx
  rfl

/-- Θ_m: `HalfLBackTail`, Ψ' and BRK-A's faces 3–4 on the segment after `b_{R,S⊗R'} ⊗ S'`. -/
def cyclicShiftThetaH3ThetaM (R R' S S' : B) :
    (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (blockBraidHalfLBackTail R R' S S') (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S')) (cyclicShiftThetaH3PentFrame R R' S S') ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ R') R S') (whiskerRightIso (whiskerRightIso (tensorIdLeft S R' (braid R S')).symm (assoc S R' (S' ⊗ R)) ≪≫ assocNat (𝟙 S) (𝟙 R') (braid R S')) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R)) ≪⊗≫
    whiskerRightIso (pentagonator S R' R S').symm ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≪⊗≫
    Iso.refl _

/-- The demate of Θ_m along `(a_{S,R',R} ⊗ S') ⊙ a_{S,R'⊗R,S'}`: the frame Φ_m of H3c on the letters after it. -/
def cyclicShiftThetaH3PhiM (R R' S S' : B) :
    blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R :=
  demateLeft (assocCounit S (R' ⊗ R) S')
    (demateLeft (whiskerRightEquivCounit (assocCounit S R' R) S') (cyclicShiftThetaH3ThetaM R R' S S'))

theorem thetaH3ThetaM_eq (R R' S S' : B) :
    cyclicShiftThetaH3ThetaM R R' S S' = whiskerLeftIso ((assoc S R' R ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R' ⊗ R) S') (cyclicShiftThetaH3PhiM R R' S S')) := by
  unfold cyclicShiftThetaH3PhiM
  rw [whiskerLeftIso_demateLeft (assocUnit S (R' ⊗ R) S') (assocCounit S (R' ⊗ R) S') (assocUnit_assocCounit_left S (R' ⊗ R) S'),
    whiskerLeftIso_demateLeft (whiskerRightEquivUnit (assocUnit S R' R) S') (whiskerRightEquivCounit (assocCounit S R' R) S')
      (whiskerRightEquiv_assocUnit_assocCounit_left S R' R S')]

/-- P₈ with `HalfLBackTail`, Ψ', faces 3–4 gathered as Θ_m. -/
def cyclicShiftThetaHeadP₈a (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') ((assoc R S R' ⊗ₘ 𝟙 S'))) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (cyclicShiftThetaH3ThetaM R R' S S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 4000000 in
theorem thetaHeadP₈_eq₈a (R R' S S' : B) : cyclicShiftThetaHeadP₈ R R' S S' = cyclicShiftThetaHeadP₈a R R' S S' := by
  unfold cyclicShiftThetaHeadP₈ cyclicShiftThetaHeadP₈a cyclicShiftThetaH3ThetaM slideAssocHexRTailA
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- P₈ with Θ_m as its letters whiskered with Φ_m. -/
def cyclicShiftThetaHeadP₈b (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≫ ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≅ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (assocInv R S (S' ⊗ R')) ≫ (braid R S ⊗ₘ 𝟙 (S' ⊗ R')) ≫ (𝟙 (S ⊗ R) ⊗ₘ braid S' R') ≫ (𝟙 (S ⊗ R) ⊗ₘ braid R' S') ≫ (assoc S R (S' ⊗ R')) ≫ (𝟙 S ⊗ₘ braid R (S' ⊗ R')) ≫ (assocInv S (S' ⊗ R') R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (blockStrandHexToHalfLeft S R' R S').symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocUnit S R' (R ⊗ S')).symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordL R S' S R' ≫ blockBraidBack R S' S R') (whiskerRightIso (assocCounit (S ⊗ R') R S').symm ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ assocInv R S (R' ⊗ S') ≫ assocInv (R ⊗ S) R' S')
      (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S').symm (assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))) (assoc (S ⊗ R') R S' ≫ ((𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R))) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerRightIso (cyclicShiftThetaMidFrameDemate R R' S S') ((assoc R S R' ⊗ₘ 𝟙 S'))) ((braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerRightIso (cyclicShiftThetaFrontFrame R R' S S') ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≫ assoc (S ⊗ R') R S' ≫ (𝟙 (S ⊗ R') ⊗ₘ braid R S') ≫ assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S') ≫ assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ (braid R (S ⊗ R') ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerLeftIso ((assoc S R' R ⊗ₘ 𝟙 S')) (whiskerLeftIso (assoc S (R' ⊗ R) S') (cyclicShiftThetaH3PhiM R R' S S'))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightIso (tensorRightIso₃₃ (hexR R S R') S') (assoc S (R' ⊗ R) S' ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')))) ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (whiskerLeftIso (assocInv R (S ⊗ R') S' ≫ (assocInv R S R' ⊗ₘ 𝟙 S')) (whiskerRightIso (slideAssocHexRTailC R S R' S') ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R))) (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ assocInv S R' S')) (whiskerRightIso (slideAssocFreePost R S R' S') (((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R'))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S R' S')) (braid R (S ⊗ (R' ⊗ S')) ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 R ⊗ₘ assoc S S' R')) (cyclicShiftThetaFN1Pre R R' S S' ≪≫ cyclicShiftThetaFN1TRfar R R' S S') ≪⊗≫
    Iso.refl _

theorem thetaHeadP₈a_eq₈b (R R' S S' : B) : cyclicShiftThetaHeadP₈a R R' S S' = cyclicShiftThetaHeadP₈b R R' S S' := by
  unfold cyclicShiftThetaHeadP₈a cyclicShiftThetaHeadP₈b
  rw [thetaH3ThetaM_eq]


end BraidedMonoidalBicategory
end Cattrace
