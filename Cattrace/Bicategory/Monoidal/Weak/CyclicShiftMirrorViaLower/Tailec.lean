import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Taileb

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 107

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`): the Yang–Baxter cell `tensorRightIso₆₆ (breenFramedIsoMirror R R' S') S` (from BRK-K′) followed by the kill of `ν_{R,R'}` in the slot `(S' ⊗ −) ⊗ S` is `tensorRightIso₆₆ (breenFramedIsoMirror R' R S').symm S` followed by the kill in the slot `(− ⊗ S') ⊗ S` (R5–R7 of the proof); the new Yang–Baxter cell cancels N2's
* reduction step 1: cancel tensorRightIso₆₆ (breenFramedIsoMirror R' R S') S with step 51 (right, 0 runs)

Continued in Tailed.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₁₉₁_eq_B₉g (R R' S S' : B) : cyclicShiftViaLowerTailF₁₉₁ R R' S S' = cyclicShiftViaLowerTailB₉g R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₉₁ cyclicShiftViaLowerTailB₉g cyclicShiftViaLowerTailSeg₃₈₅ cyclicShiftViaLowerTailSeg₃₈₄ cyclicShiftViaLowerTailSeg₃₈₃ cyclicShiftViaLowerTailSeg₃₈₂ cyclicShiftViaLowerTailSeg₃₈₁ cyclicShiftViaLowerTailPair₁₁₉x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- BRK-K at `(R, R', S')` along `− ⊗ S` -/
def cyclicShiftViaLowerTailB₉ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivUnit (assocUnit R' R S') S) (assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₆₈ R R' S S') (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R' R S').symm S) (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' R S') S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R R') S') S) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R R' S') S) (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₈₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailB₉g_eq_B₉ (R R' S S' : B) : cyclicShiftViaLowerTailB₉g R R' S S' = cyclicShiftViaLowerTailB₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailB₉g cyclicShiftViaLowerTailB₉
  rw [braid_kill_through_yangBaxter_eq_tensorRight R R' S' S]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailF₁₉₁_eq_B₉_d (R R' S S' : B) : cyclicShiftViaLowerTailF₁₉₁ R R' S S' = cyclicShiftViaLowerTailB₉ R R' S S' := by
  rw [viaLowerTailF₁₉₁_eq_B₉g, viaLowerTailB₉g_eq_B₉]

/-- `D₃₁₉` with `F₁₉₁` replaced by `B₉`. -/
def cyclicShiftViaLowerTailD₃₂₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₂₉ R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailB₉ R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    cyclicShiftViaLowerTailF₁₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₁₉_eq_D₃₂₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₁₉ R R' S S' = cyclicShiftViaLowerTailD₃₂₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₁₉ cyclicShiftViaLowerTailD₃₂₁
  rw [viaLowerTailF₁₉₁_eq_B₉_d]

/-- `D₃₂₀` with `D₃₁₉` replaced by `D₃₂₁`. -/
def cyclicShiftViaLowerTailD₃₂₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₇₉ R R' S S') (assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₀ R R' S S') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailD₃₂₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₂₀_eq_D₃₂₂ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₂₀ R R' S S' = cyclicShiftViaLowerTailD₃₂₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₂₀ cyclicShiftViaLowerTailD₃₂₂
  rw [viaLowerTailD₃₁₉_eq_D₃₂₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₈₈ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≅
      (assoc R' R S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₆₇ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit R' R S') S) (assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailSeg₂₆₈ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₈₉ (R R' S S' : B) :
    (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (R' ⊗ S')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit R' R S') S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R R') S') S) ((assoc R R' S' ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (assocCounit R R' S') S ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₉₀ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S) ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₈₇ R R' S S' ≪⊗≫
    Iso.refl _

/-- `B₉` cut into segments. -/
def cyclicShiftViaLowerTailL₆₃₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₈ R R' S S') (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R' R S').symm S) (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₉ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₉₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailB₉_eq_L₆₃₂ (R R' S S' : B) : cyclicShiftViaLowerTailB₉ R R' S S' = cyclicShiftViaLowerTailL₆₃₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailB₉ cyclicShiftViaLowerTailL₆₃₂ cyclicShiftViaLowerTailSeg₃₈₈ cyclicShiftViaLowerTailSeg₃₈₉ cyclicShiftViaLowerTailSeg₃₉₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `tensorRightIso₆₆ e.symm S` written as `(tensorRightIso₆₆ e S).symm` (`tensorRightIso₆₆_symm`, BrickTransportR4). -/
def cyclicShiftViaLowerTailN₅ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₈ R R' S S') (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirror R' R S') S).symm) (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₉ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₉₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₆₃₂_eq_N₅ (R R' S S' : B) : cyclicShiftViaLowerTailL₆₃₂ R R' S S' = cyclicShiftViaLowerTailN₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₆₃₂ cyclicShiftViaLowerTailN₅
  rw [tensorRightIso₆₆_symm (breenFramedIsoMirror R' R S')]

theorem viaLowerTailB₉_eq_N₅_d (R R' S S' : B) : cyclicShiftViaLowerTailB₉ R R' S S' = cyclicShiftViaLowerTailN₅ R R' S S' := by
  rw [viaLowerTailB₉_eq_L₆₃₂, viaLowerTailL₆₃₂_eq_N₅]

/-- `D₃₂₁` with `B₉` replaced by `N₅`. -/
def cyclicShiftViaLowerTailD₃₂₃ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₂₉ R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailN₅ R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    cyclicShiftViaLowerTailF₁₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₂₁_eq_D₃₂₃ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₂₁ R R' S S' = cyclicShiftViaLowerTailD₃₂₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₂₁ cyclicShiftViaLowerTailD₃₂₃
  rw [viaLowerTailB₉_eq_N₅_d]

/-- `D₃₂₂` with `D₃₂₁` replaced by `D₃₂₃`. -/
def cyclicShiftViaLowerTailD₃₂₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₇₉ R R' S S') (assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₀ R R' S S') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailD₃₂₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₂₂_eq_D₃₂₄ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₂₂ R R' S S' = cyclicShiftViaLowerTailD₃₂₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₂₂ cyclicShiftViaLowerTailD₃₂₄
  rw [viaLowerTailD₃₂₁_eq_D₃₂₃]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₉₁ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      (assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₃₆₇ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivUnit (assocUnit R' R S') S) (assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S))) ≪⊗≫
    Iso.refl _

/-- `Seg₃₈₈` cut into segments. -/
def cyclicShiftViaLowerTailL₆₃₃ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≅
      (assoc R' R S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S)) (tensorRightIso₆₆ (breenFramedIsoMirror R' R S') S) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₃₈₈_eq_L₆₃₃ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₈₈ R R' S S' = cyclicShiftViaLowerTailL₆₃₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₈₈ cyclicShiftViaLowerTailL₆₃₃ cyclicShiftViaLowerTailSeg₂₆₈ cyclicShiftViaLowerTailSeg₃₉₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `N₅` with `Seg₃₈₈` cut into segments. -/
def cyclicShiftViaLowerTailL₆₃₄ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailL₆₃₃ R R' S S') (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirror R' R S') S).symm) (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₉ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₉₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailN₅_eq_L₆₃₄ (R R' S S' : B) : cyclicShiftViaLowerTailN₅ R R' S S' = cyclicShiftViaLowerTailL₆₃₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailN₅ cyclicShiftViaLowerTailL₆₃₄
  rw [viaLowerTailSeg₃₈₈_eq_L₆₃₃]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₅₃ (R R' S S' : B) := (tensorRightIso₆₆ (breenFramedIsoMirror R' R S') S) ≪≫ ((tensorRightIso₆₆ (breenFramedIsoMirror R' R S') S).symm)

theorem viaLowerTailPairC₅₃_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₅₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After BRK-K along `− ⊗ S`, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₉₂g (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPairC₅₃ R R' S S') (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₉ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₉₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₆₃₄_eq_F₁₉₂g (R R' S S' : B) : cyclicShiftViaLowerTailL₆₃₄ R R' S S' = cyclicShiftViaLowerTailF₁₉₂g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₆₃₄ cyclicShiftViaLowerTailF₁₉₂g cyclicShiftViaLowerTailL₆₃₃ cyclicShiftViaLowerTailPairC₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After BRK-K along `− ⊗ S`, reduction step 1. -/
def cyclicShiftViaLowerTailF₁₉₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S))) (assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₉ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₉₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₉₂g_eq_F₁₉₂ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₉₂g R R' S S' = cyclicShiftViaLowerTailF₁₉₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₉₂g cyclicShiftViaLowerTailF₁₉₂
  rw [viaLowerTailPairC₅₃_eq]

theorem viaLowerTailN₅_eq_F₁₉₂_d (R R' S S' : B) : cyclicShiftViaLowerTailN₅ R R' S S' = cyclicShiftViaLowerTailF₁₉₂ R R' S S' := by
  rw [viaLowerTailN₅_eq_L₆₃₄, viaLowerTailL₆₃₄_eq_F₁₉₂g, viaLowerTailF₁₉₂g_eq_F₁₉₂]

end BraidedMonoidalBicategory
end Cattrace
