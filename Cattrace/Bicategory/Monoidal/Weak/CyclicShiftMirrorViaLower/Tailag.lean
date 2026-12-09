import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailaf

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 7

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* wrappers: every typed chain definition of the start chain (π's five steps, the path of N2 with the two slide paths and the dressing, s1 … s6 with their frames D, E, F, ρ's steps, the mirror kit's Frame₅ᵐ and s1ᵐ … s6ᵐ with their frames, inverted where the chain has them inverted) as a form of its own with the same cells; `cyclicShiftViaLowerTailX₁` = the start chain on these forms

Continued in Tailah.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₁₉_eq_W₂₀ (R R' S S' : B) : cyclicShiftViaLowerTailW₁₉ R R' S S' = cyclicShiftViaLowerTailW₂₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₁₉ cyclicShiftViaLowerTailW₂₀ cyclicShiftViaLowerTailM₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₂₀_wrap (R R' S S' : B) : (blockBraidSlideFstPath R' R S' S).symm = cyclicShiftViaLowerTailW₂₀ R R' S S' := by
  rw [viaLowerTailW₁₉_open, viaLowerTailW₁₉_eq_W₂₀]

/-- The chain of `cyclicShiftMirrorN2Path R R' S S'` with its sub-chains as forms of their own. -/
def cyclicShiftViaLowerTailW₂₁ (R R' S S' : B) :
    (braid R' R ⊗ₘ braid S' S) ≫ (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≅
      (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≫ (braid S' S ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((blockUnitMerge (braid R' R) (braid S' S)).symm) (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftViaLowerTailW₁₆ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftViaLowerTailW₁₈ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailW₂₀ R R' S S') ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (unitBlockMerge (braid S' S) (braid R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailW₁₄_eq_W₂₁ (R R' S S' : B) : cyclicShiftViaLowerTailW₁₄ R R' S S' = cyclicShiftViaLowerTailW₂₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₁₄ cyclicShiftViaLowerTailW₂₁
  rw [viaLowerTailW₁₆_wrap R R' S S', viaLowerTailW₂₀_wrap R R' S S', viaLowerTailW₁₈_wrap R R' S S']

/-- The cells of `cyclicShiftMirrorN2Path R R' S S'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₁₀ (R R' S S' : B) :
    (braid R' R ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((blockUnitMerge (braid R' R) (braid S' S)).symm) (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftViaLowerTailM₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftViaLowerTailM₈ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₉ R R' S S') ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (unitBlockMerge (braid S' S) (braid R' R)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorN2Path R R' S S'` as the one cell `cyclicShiftViaLowerTailM₁₀`, whiskered. -/
def cyclicShiftViaLowerTailW₂₂ (R R' S S' : B) :
    (braid R' R ⊗ₘ braid S' S) ≫ (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≅
      (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≫ (braid S' S ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailM₁₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₂₁_eq_W₂₂ (R R' S S' : B) : cyclicShiftViaLowerTailW₂₁ R R' S S' = cyclicShiftViaLowerTailW₂₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₂₁ cyclicShiftViaLowerTailW₂₂ cyclicShiftViaLowerTailW₁₆ cyclicShiftViaLowerTailW₁₈ cyclicShiftViaLowerTailW₂₀ cyclicShiftViaLowerTailM₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₂₂_wrap (R R' S S' : B) : cyclicShiftMirrorN2Path R R' S S' = cyclicShiftViaLowerTailW₂₂ R R' S S' := by
  rw [viaLowerTailW₁₄_open, viaLowerTailW₁₄_eq_W₂₁, viaLowerTailW₂₁_eq_W₂₂]

/-- The chain of `cyclicShiftReduce₅Step1 R R' S S'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₂₃ (R R' S S' : B) :
    cyclicShiftOpenWord₅ R R' S S' ≅
      cyclicShiftWord₅₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftFrameD R R' S S') (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S' R').symm S) (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₂₃_open (R R' S S' : B) : cyclicShiftReduce₅Step1 R R' S S' = cyclicShiftViaLowerTailW₂₃ R R' S S' := by
  unfold cyclicShiftReduce₅Step1 cyclicShiftViaLowerTailW₂₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]

/-- The chain of `cyclicShiftFrameD R R' S S'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₂₄ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≅
      assoc R' R S' ⊗ₘ 𝟙 S :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R' R S' S).symm) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S) (whiskerRightIso (whiskerLeftEquivCounit R' (assocUnit R S' S).symm) (assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S)) ((assocUnit R' (R ⊗ S') S).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₂₄_open (R R' S S' : B) : cyclicShiftFrameD R R' S S' = cyclicShiftViaLowerTailW₂₄ R R' S S' := by
  unfold cyclicShiftFrameD cyclicShiftViaLowerTailW₂₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]

/-- The cells of `cyclicShiftFrameD R R' S S'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₁₁ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≅
      (assoc R' R S' ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator R' R S' S).symm) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S) (whiskerRightIso (whiskerLeftEquivCounit R' (assocUnit R S' S).symm) (assocInv R' (R ⊗ S') S)) ≪⊗≫
    whiskerLeftIso ((assoc R' R S' ⊗ₘ 𝟙 S)) ((assocUnit R' (R ⊗ S') S).symm) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftFrameD R R' S S'` as the one cell `cyclicShiftViaLowerTailM₁₁`, whiskered. -/
def cyclicShiftViaLowerTailW₂₅ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≅
      assoc R' R S' ⊗ₘ 𝟙 S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailM₁₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₂₄_eq_W₂₅ (R R' S S' : B) : cyclicShiftViaLowerTailW₂₄ R R' S S' = cyclicShiftViaLowerTailW₂₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₂₄ cyclicShiftViaLowerTailW₂₅ cyclicShiftViaLowerTailM₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₂₅_wrap (R R' S S' : B) : cyclicShiftFrameD R R' S S' = cyclicShiftViaLowerTailW₂₅ R R' S S' := by
  rw [viaLowerTailW₂₄_open, viaLowerTailW₂₄_eq_W₂₅]

/-- The chain of `cyclicShiftReduce₅Step1 R R' S S'` with its sub-chains as forms of their own. -/
def cyclicShiftViaLowerTailW₂₆ (R R' S S' : B) :
    cyclicShiftOpenWord₅ R R' S S' ≅
      cyclicShiftWord₅₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailW₂₅ R R' S S') (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror R S' R').symm S) (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailW₂₃_eq_W₂₆ (R R' S S' : B) : cyclicShiftViaLowerTailW₂₃ R R' S S' = cyclicShiftViaLowerTailW₂₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₂₃ cyclicShiftViaLowerTailW₂₆
  rw [viaLowerTailW₂₅_wrap R R' S S']

/-- The cells of `cyclicShiftReduce₅Step1 R R' S S'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₁₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≅
      (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ ((braid S' R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailM₁₁ R R' S S') (((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S))) ≪⊗≫
    tensorRightIso₆₆ (breenFramedIsoMirror R S' R').symm S ≪⊗≫
    Iso.refl _

/-- `cyclicShiftReduce₅Step1 R R' S S'` as the one cell `cyclicShiftViaLowerTailM₁₂`, whiskered. -/
def cyclicShiftViaLowerTailW₂₇ (R R' S S' : B) :
    cyclicShiftOpenWord₅ R R' S S' ≅
      cyclicShiftWord₅₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailM₁₂ R R' S S') (((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
