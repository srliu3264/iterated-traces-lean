import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailaa

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 2

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* the chain `cyclicShiftViaLowerTailX₀` = (the path `π_{S,R}`, `N2`, s1 … s6, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, on the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'`; `viaLowerTail_steps_eq`
* wrappers: every typed chain definition of the start chain (π's five steps, the path of N2 with the two slide paths and the dressing, s1 … s6 with their frames D, E, F, ρ's steps, the mirror kit's Frame₅ᵐ and s1ᵐ … s6ᵐ with their frames, inverted where the chain has them inverted) as a form of its own with the same cells; `cyclicShiftViaLowerTailX₁` = the start chain on these forms

Continued in Tailac.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- The tail path of (u6) (with s1 … s6 and ρ's three steps written out) followed by the inverse of the mirror kit's canonical reduction (Frame₅ᵐ, s1ᵐ … s6ᵐ), as the chain `cyclicShiftViaLowerTailX₀`. -/
theorem viaLowerTail_steps_eq (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorPiSteps S S' R R') (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≪⊗≫ whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorN2Path R R' S S') ≪⊗≫ whiskerLeftIso (braid S' R ⊗ₘ braid R' S) (whiskerRightIso (cyclicShiftReduce₅Step1 R R' S S' ≪≫ cyclicShiftReduce₅Step2 R R' S S' ≪≫ cyclicShiftReduce₅Step3 R R' S S' ≪≫ cyclicShiftReduce₅Step4 R R' S S' ≪≫ cyclicShiftReduce₅Step5 R R' S S' ≪≫ cyclicShiftViaLowerTailS6 R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫ (cyclicShiftViaLowerTailRho₁ R R' S S' ≪≫ cyclicShiftMirrorRhoStep₂ R R' S S' ≪≫ cyclicShiftViaLowerTailRho₃ R R' S S') : cyclicShiftMirrorOpenWord₅ S S' R R' ≅ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪≫ (cyclicShiftMirrorFrame₅ S S' R R' ≪≫ cyclicShiftMirrorReduce₅Step1 S S' R R' ≪≫ cyclicShiftMirrorReduce₅Step2 S S' R R' ≪≫ cyclicShiftMirrorReduce₅Step3 S S' R R' ≪≫ cyclicShiftMirrorReduce₅Step4 S S' R R' ≪≫ cyclicShiftMirrorReduce₅Step5 S S' R R' ≪≫ cyclicShiftViaLowerTailS6m S S' R R').symm = cyclicShiftViaLowerTailX₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailX₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The far move of s4ᵐ, inverted, as the two tensorator merges of `b_{S',R}` and `b_{R',S}`: `braidInterchange X Y Z W` is the inverse of `blockInterchange (b_{X,Z}) (b_{Y,W}) = unitBlockMerge ≪≫ blockUnitMerge⁻¹` (`braidInterchange_eq_blockInterchange_symm`, BrickKillInterchangeR1), at `(S', R', R, S)`. -/
theorem viaLowerTail_farMove (R R' S S' : B) :
    (braidInterchange S' R' R S).symm =
      unitBlockMerge (braid S' R) (braid R' S) ≪≫ (blockUnitMerge (braid S' R) (braid R' S)).symm := by
  rw [braidInterchange_eq_blockInterchange_symm, Iso.symm_symm_eq]
  rfl

/-- The chain of `cyclicShiftMirrorPiSteps S S' R R'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₁ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ S S' R R' ≅
      cyclicShiftMirrorPiWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorPiStep₁ S S' R R' ≪⊗≫
    cyclicShiftMirrorPiStep₂ S S' R R' ≪⊗≫
    cyclicShiftMirrorPiStep₃ S S' R R' ≪⊗≫
    cyclicShiftMirrorPiStep₄ S S' R R' ≪⊗≫
    cyclicShiftMirrorPiStep₅ S S' R R' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
