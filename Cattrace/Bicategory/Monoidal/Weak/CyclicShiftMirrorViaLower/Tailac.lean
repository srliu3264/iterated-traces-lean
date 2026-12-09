import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailab

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 3

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* wrappers: every typed chain definition of the start chain (π's five steps, the path of N2 with the two slide paths and the dressing, s1 … s6 with their frames D, E, F, ρ's steps, the mirror kit's Frame₅ᵐ and s1ᵐ … s6ᵐ with their frames, inverted where the chain has them inverted) as a form of its own with the same cells; `cyclicShiftViaLowerTailX₁` = the start chain on these forms

Continued in Tailad.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₁_open (R R' S S' : B) : cyclicShiftMirrorPiSteps S S' R R' = cyclicShiftViaLowerTailW₁ R R' S S' := by
  unfold cyclicShiftMirrorPiSteps cyclicShiftViaLowerTailW₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The chain of `cyclicShiftMirrorPiStep₁ S S' R R'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₂ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ S S' R R' ≅
      cyclicShiftMirrorPiWord₁ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid S' R) (𝟙 R') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid S' R) R' S) (assocInv (R ⊗ S') R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftPentR3 R' S' R S) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₂_open (R R' S S' : B) : cyclicShiftMirrorPiStep₁ S S' R R' = cyclicShiftViaLowerTailW₂ R R' S S' := by
  unfold cyclicShiftMirrorPiStep₁ cyclicShiftViaLowerTailW₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]

/-- The cells of `cyclicShiftMirrorPiStep₁ S S' R R'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₁ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≅
      (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid S' R) (𝟙 R') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid S' R) R' S) (assocInv (R ⊗ S') R' S)) ((assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftPentR3 R' S' R S) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiStep₁ S S' R R'` as the one cell `cyclicShiftViaLowerTailM₁`, whiskered. -/
def cyclicShiftViaLowerTailW₃ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ S S' R R' ≅
      cyclicShiftMirrorPiWord₁ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₂_eq_W₃ (R R' S S' : B) : cyclicShiftViaLowerTailW₂ R R' S S' = cyclicShiftViaLowerTailW₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₂ cyclicShiftViaLowerTailW₃ cyclicShiftViaLowerTailM₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₃_wrap (R R' S S' : B) : cyclicShiftMirrorPiStep₁ S S' R R' = cyclicShiftViaLowerTailW₃ R R' S S' := by
  rw [viaLowerTailW₂_open, viaLowerTailW₂_eq_W₃]

/-- The chain of `cyclicShiftMirrorPiStep₂ S S' R R'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₄ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₁ S S' R R' ≅
      cyclicShiftMirrorPiWord₂ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso ((whiskerLeftEquivCounit (R ⊗ S') (syllepsis R' S)).symm) (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (whiskerRightIso (tensorIdLeft R S' (braid S R')).symm (assoc R S' (R' ⊗ S)) ≪≫ assocNat (𝟙 R) (𝟙 S') (braid S R')) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₄_open (R R' S S' : B) : cyclicShiftMirrorPiStep₂ S S' R R' = cyclicShiftViaLowerTailW₄ R R' S S' := by
  unfold cyclicShiftMirrorPiStep₂ cyclicShiftViaLowerTailW₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]

/-- The cells of `cyclicShiftMirrorPiStep₂ S S' R R'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso ((whiskerLeftEquivCounit (R ⊗ S') (syllepsis R' S)).symm) (assoc R S' (R' ⊗ S))) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (tensorIdLeft R S' (braid S R')).symm (assoc R S' (R' ⊗ S)) ≪≫ assocNat (𝟙 R) (𝟙 S') (braid S R')) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiStep₂ S S' R R'` as the one cell `cyclicShiftViaLowerTailM₂`, whiskered. -/
def cyclicShiftViaLowerTailW₅ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₁ S S' R R' ≅
      cyclicShiftMirrorPiWord₂ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₂ R R' S S') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₄_eq_W₅ (R R' S S' : B) : cyclicShiftViaLowerTailW₄ R R' S S' = cyclicShiftViaLowerTailW₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₄ cyclicShiftViaLowerTailW₅ cyclicShiftViaLowerTailM₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₅_wrap (R R' S S' : B) : cyclicShiftMirrorPiStep₂ S S' R R' = cyclicShiftViaLowerTailW₅ R R' S S' := by
  rw [viaLowerTailW₄_open, viaLowerTailW₄_eq_W₅]

/-- The chain of `cyclicShiftMirrorPiStep₃ S S' R R'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₆ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₂ S S' R R' ≅
      cyclicShiftMirrorPiWord₃ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₆_open (R R' S S' : B) : cyclicShiftMirrorPiStep₃ S S' R R' = cyclicShiftViaLowerTailW₆ R R' S S' := by
  unfold cyclicShiftMirrorPiStep₃ cyclicShiftViaLowerTailW₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The cells of `cyclicShiftMirrorPiStep₃ S S' R R'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S))) ((assocCounit R (R' ⊗ S') S).symm) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 R) (braid S' R') (𝟙 S)) (assoc R (R' ⊗ S') S) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiStep₃ S S' R R'` as the one cell `cyclicShiftViaLowerTailM₃`, whiskered. -/
def cyclicShiftViaLowerTailW₇ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₂ S S' R R' ≅
      cyclicShiftMirrorPiWord₃ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (whiskerRightIso (cyclicShiftViaLowerTailM₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₆_eq_W₇ (R R' S S' : B) : cyclicShiftViaLowerTailW₆ R R' S S' = cyclicShiftViaLowerTailW₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₆ cyclicShiftViaLowerTailW₇ cyclicShiftViaLowerTailM₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₇_wrap (R R' S S' : B) : cyclicShiftMirrorPiStep₃ S S' R R' = cyclicShiftViaLowerTailW₇ R R' S S' := by
  rw [viaLowerTailW₆_open, viaLowerTailW₆_eq_W₇]

/-- The chain of `cyclicShiftMirrorPiStep₄ S S' R R'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₈ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₃ S S' R R' ≅
      cyclicShiftMirrorPiWord₄ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S) ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (tensorIdLeft R R' (braid S' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftPentR0 S S' R' R) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₈_open (R R' S S' : B) : cyclicShiftMirrorPiStep₄ S S' R R' = cyclicShiftViaLowerTailW₈ R R' S S' := by
  unfold cyclicShiftMirrorPiStep₄ cyclicShiftViaLowerTailW₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The cells of `cyclicShiftMirrorPiStep₄ S S' R R'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₄ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S) ≪≫ whiskerLeftIso (assocInv R R' (S' ⊗ S)) (tensorIdLeft R R' (braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftPentR0 S S' R' R) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiStep₄ S S' R R'` as the one cell `cyclicShiftViaLowerTailM₄`, whiskered. -/
def cyclicShiftViaLowerTailW₉ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₃ S S' R R' ≅
      cyclicShiftMirrorPiWord₄ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailM₄ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₈_eq_W₉ (R R' S S' : B) : cyclicShiftViaLowerTailW₈ R R' S S' = cyclicShiftViaLowerTailW₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₈ cyclicShiftViaLowerTailW₉ cyclicShiftViaLowerTailM₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₉_wrap (R R' S S' : B) : cyclicShiftMirrorPiStep₄ S S' R R' = cyclicShiftViaLowerTailW₉ R R' S S' := by
  rw [viaLowerTailW₈_open, viaLowerTailW₈_eq_W₉]

/-- The chain of `cyclicShiftMirrorPiStep₅ S S' R R'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₁₀ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₄ S S' R R' ≅
      cyclicShiftMirrorPiWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) (whiskerRightIso ((whiskerRightEquivCounit (syllepsis R R') (S' ⊗ S)).symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (blockUnitMerge (braid R' R) (braid S' S)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (whiskerLeftIso (assoc (R ⊗ R') S' S) (tensorIdRight (braid R R') S' S).symm ≪≫ (assocNat (braid R R') (𝟙 S') (𝟙 S)).symm) ((braid R' R ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₁₀_open (R R' S S' : B) : cyclicShiftMirrorPiStep₅ S S' R R' = cyclicShiftViaLowerTailW₁₀ R R' S S' := by
  unfold cyclicShiftMirrorPiStep₅ cyclicShiftViaLowerTailW₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The cells of `cyclicShiftMirrorPiStep₅ S S' R R'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₅ (R R' S S' : B) :
    assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≅
      ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S) (whiskerRightIso ((whiskerRightEquivCounit (syllepsis R R') (S' ⊗ S)).symm) ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    whiskerLeftIso (assoc (R ⊗ R') S' S ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S))) (blockUnitMerge (braid R' R) (braid S' S)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assoc (R ⊗ R') S' S) (tensorIdRight (braid R R') S' S).symm ≪≫ (assocNat (braid R R') (𝟙 S') (𝟙 S)).symm) ((braid R' R ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiStep₅ S S' R R'` as the one cell `cyclicShiftViaLowerTailM₅`, whiskered. -/
def cyclicShiftViaLowerTailW₁₁ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₄ S S' R R' ≅
      cyclicShiftMirrorPiWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailM₅ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₁₀_eq_W₁₁ (R R' S S' : B) : cyclicShiftViaLowerTailW₁₀ R R' S S' = cyclicShiftViaLowerTailW₁₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₁₀ cyclicShiftViaLowerTailW₁₁ cyclicShiftViaLowerTailM₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₁₁_wrap (R R' S S' : B) : cyclicShiftMirrorPiStep₅ S S' R R' = cyclicShiftViaLowerTailW₁₁ R R' S S' := by
  rw [viaLowerTailW₁₀_open, viaLowerTailW₁₀_eq_W₁₁]

/-- The chain of `cyclicShiftMirrorPiSteps S S' R R'` with its sub-chains as forms of their own. -/
def cyclicShiftViaLowerTailW₁₂ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ S S' R R' ≅
      cyclicShiftMirrorPiWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailW₃ R R' S S' ≪⊗≫
    cyclicShiftViaLowerTailW₅ R R' S S' ≪⊗≫
    cyclicShiftViaLowerTailW₇ R R' S S' ≪⊗≫
    cyclicShiftViaLowerTailW₉ R R' S S' ≪⊗≫
    cyclicShiftViaLowerTailW₁₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailW₁_eq_W₁₂ (R R' S S' : B) : cyclicShiftViaLowerTailW₁ R R' S S' = cyclicShiftViaLowerTailW₁₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₁ cyclicShiftViaLowerTailW₁₂
  rw [viaLowerTailW₃_wrap R R' S S', viaLowerTailW₅_wrap R R' S S', viaLowerTailW₇_wrap R R' S S', viaLowerTailW₉_wrap R R' S S', viaLowerTailW₁₁_wrap R R' S S']

/-- The cells of `cyclicShiftMirrorPiSteps S S' R R'` on the letters they act on. -/
def cyclicShiftViaLowerTailM₆ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₂ R R' S S') ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (whiskerRightIso (cyclicShiftViaLowerTailM₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailM₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailM₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiSteps S S' R R'` as the one cell `cyclicShiftViaLowerTailM₆`, whiskered. -/
def cyclicShiftViaLowerTailW₁₃ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ S S' R R' ≅
      cyclicShiftMirrorPiWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailM₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailW₁₂_eq_W₁₃ (R R' S S' : B) : cyclicShiftViaLowerTailW₁₂ R R' S S' = cyclicShiftViaLowerTailW₁₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailW₁₂ cyclicShiftViaLowerTailW₁₃ cyclicShiftViaLowerTailW₃ cyclicShiftViaLowerTailW₅ cyclicShiftViaLowerTailW₇ cyclicShiftViaLowerTailW₉ cyclicShiftViaLowerTailW₁₁ cyclicShiftViaLowerTailM₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailW₁₃_wrap (R R' S S' : B) : cyclicShiftMirrorPiSteps S S' R R' = cyclicShiftViaLowerTailW₁₃ R R' S S' := by
  rw [viaLowerTailW₁_open, viaLowerTailW₁_eq_W₁₂, viaLowerTailW₁₂_eq_W₁₃]

/-- The chain of `cyclicShiftMirrorN2Path R R' S S'`, as a form of its own. -/
def cyclicShiftViaLowerTailW₁₄ (R R' S S' : B) :
    (braid R' R ⊗ₘ braid S' S) ≫ (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≅
      (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≫ (braid S' S ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((blockUnitMerge (braid R' R) (braid S' S)).symm) (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) ((blockBraidSlideSndPath R R' S' S).symm) ≪⊗≫
    whiskerLeftIso ((braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso ((blockBraidDressing R R' S' S).symm) (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerRightIso ((blockBraidSlideFstPath R' R S' S).symm) ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) (unitBlockMerge (braid S' S) (braid R' R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
