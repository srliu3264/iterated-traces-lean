import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailcjb

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 63

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* **BRK-KK**, the zigzag of the symmetry axiom (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`, BrickSyllepsisZigzag): π's un-kill `ν_{R',S}⁻¹` in the slot `(R ⊗ S') ⊗ −` in front of the crossing `b_{R',S}`, followed by the kill `ν_{S,R'}` of the new `b_{S,R'}` with that crossing, is the identity (R12, R13 of the proof — the one use of the symmetry axiom). First the tensorator merging `b_{S',R}` and the new `b_{R',S}` (π's step 2) is exchanged behind the kill
* SL-L backwards (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`, Region6fT20f): the passages of `b_{R',R}` (N2's slide path) and of `b_{R,R'}` (ρ's step 2) through `a•_{S',S,·}`, the two unit constraints and ρ's block kill of `ν_{R,R'}` in the slot `(S' ⊗ S) ⊗ −` are the nested kill in the slot `S' ⊗ (S ⊗ −)` in front of `a•`

Continued in Tailcl.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₁₈₈_eq_B₅g (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₈ R R' S S' = cyclicShiftViaLowerTailB₅g R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₈₈ cyclicShiftViaLowerTailB₅g cyclicShiftViaLowerTailPair₅₉x
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- BRK-KK at the crossing `R'×S` under `(R ⊗ S') ⊗ −` -/
def cyclicShiftViaLowerTailB₅ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailPair₅₉Y R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailB₅g_eq_B₅ (R R' S S' : B) : cyclicShiftViaLowerTailB₅g R R' S S' = cyclicShiftViaLowerTailB₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailB₅g cyclicShiftViaLowerTailB₅
  rw [syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₁₈₈_eq_B₅_d (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₈ R R' S S' = cyclicShiftViaLowerTailB₅ R R' S S' := by
  rw [viaLowerTailSeg₁₈₈_eq_B₅g, viaLowerTailB₅g_eq_B₅]

/-- `L₂₉₈` with `Seg₁₈₈` replaced by `B₅`. -/
def cyclicShiftViaLowerTailD₂₄₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailB₅ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₈₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₂₉₈_eq_D₂₄₄ (R R' S S' : B) : cyclicShiftViaLowerTailL₂₉₈ R R' S S' = cyclicShiftViaLowerTailD₂₄₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₂₉₈ cyclicShiftViaLowerTailD₂₄₄
  rw [viaLowerTailSeg₁₈₈_eq_B₅_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₁₉₀ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (assocInvNat (𝟙 S') (𝟙 S) (braid R R') ≪≫ whiskerLeftIso (assocInv S' S (R ⊗ R')) (tensorIdLeft S' S (braid R R'))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₁₉₁ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₆₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerTailSeg₁₆₉ R R' S S') (assocInv S' S (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₁₇₀` cut into segments. -/
def cyclicShiftViaLowerTailL₂₉₉ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₁₉₀ R R' S S') ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (cyclicShiftViaLowerTailSeg₁₉₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₁₇₀_eq_L₂₉₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₇₀ R R' S S' = cyclicShiftViaLowerTailL₂₉₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₇₀ cyclicShiftViaLowerTailL₂₉₉ cyclicShiftViaLowerTailPair₅₃Y cyclicShiftViaLowerTailSeg₁₉₀ cyclicShiftViaLowerTailSeg₁₉₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₁₈₅` with `Seg₁₇₀` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₀ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerTailL₂₉₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₁₈₅_eq_L₃₀₀ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₅ R R' S S' = cyclicShiftViaLowerTailL₃₀₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₈₅ cyclicShiftViaLowerTailL₃₀₀
  rw [viaLowerTailSeg₁₇₀_eq_L₂₉₉]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₁₉₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₀ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₁₈₅` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₁₉₂ R R' S S') ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (cyclicShiftViaLowerTailSeg₁₉₁ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₀₀_eq_L₃₀₁ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₀₀ R R' S S' = cyclicShiftViaLowerTailL₃₀₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₀₀ cyclicShiftViaLowerTailL₃₀₁ cyclicShiftViaLowerTailL₂₉₉ cyclicShiftViaLowerTailSeg₁₉₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₁₈₅_eq_L₃₀₁_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₅ R R' S S' = cyclicShiftViaLowerTailL₃₀₁ R R' S S' := by
  rw [viaLowerTailSeg₁₈₅_eq_L₃₀₀, viaLowerTailL₃₀₀_eq_L₃₀₁]

/-- `Seg₁₈₇` with `Seg₁₈₅` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₃₀₁ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailPair₅₅Y R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₁₈₇_eq_L₃₀₂ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₇ R R' S S' = cyclicShiftViaLowerTailL₃₀₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₈₇ cyclicShiftViaLowerTailL₃₀₂
  rw [viaLowerTailSeg₁₈₅_eq_L₃₀₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₁₉₃ (R R' S S' : B) :
    assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₁₉₁ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailPair₅₅Y R R' S S') ≪⊗≫
    Iso.refl _

/-- `Seg₁₈₇` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₃ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₁₉₂ R R' S S') ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (cyclicShiftViaLowerTailSeg₁₉₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₀₂_eq_L₃₀₃ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₀₂ R R' S S' = cyclicShiftViaLowerTailL₃₀₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₀₂ cyclicShiftViaLowerTailL₃₀₃ cyclicShiftViaLowerTailL₃₀₁ cyclicShiftViaLowerTailSeg₁₉₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₁₈₇_eq_L₃₀₃_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₇ R R' S S' = cyclicShiftViaLowerTailL₃₀₃ R R' S S' := by
  rw [viaLowerTailSeg₁₈₇_eq_L₃₀₂, viaLowerTailL₃₀₂_eq_L₃₀₃]

/-- `Seg₁₈₉` with `Seg₁₈₇` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₄ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailL₃₀₃ R R' S S' ≪⊗≫
    cyclicShiftViaLowerTailF₁₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₁₈₉_eq_L₃₀₄ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₉ R R' S S' = cyclicShiftViaLowerTailL₃₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₈₉ cyclicShiftViaLowerTailL₃₀₄
  rw [viaLowerTailSeg₁₈₇_eq_L₃₀₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₁₉₄ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₂ R R' S S' ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₁₉₅ (R R' S S' : B) :
    (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (cyclicShiftViaLowerTailSeg₁₉₃ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailF₁₀₁ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₁₈₉` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₅ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₁₉₄ R R' S S') ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R) ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₀₄_eq_L₃₀₅ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₀₄ R R' S S' = cyclicShiftViaLowerTailL₃₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₀₄ cyclicShiftViaLowerTailL₃₀₅ cyclicShiftViaLowerTailL₃₀₃ cyclicShiftViaLowerTailSeg₁₉₄ cyclicShiftViaLowerTailSeg₁₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₁₈₉_eq_L₃₀₅_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₈₉ R R' S S' = cyclicShiftViaLowerTailL₃₀₅ R R' S S' := by
  rw [viaLowerTailSeg₁₈₉_eq_L₃₀₄, viaLowerTailL₃₀₄_eq_L₃₀₅]

/-- `D₂₄₄` with `Seg₁₈₉` cut into segments. -/
def cyclicShiftViaLowerTailL₃₀₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailB₅ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailL₃₀₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₂₄₄_eq_L₃₀₆ (R R' S S' : B) : cyclicShiftViaLowerTailD₂₄₄ R R' S S' = cyclicShiftViaLowerTailL₃₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₂₄₄ cyclicShiftViaLowerTailL₃₀₆
  rw [viaLowerTailSeg₁₈₉_eq_L₃₀₅_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerTailPair₆₀Y (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailD₂₁₉ R R' S S') ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₁₀₀ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₁₆₆ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (braidInterchange R R' S' S) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₄ R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₆₀ (R R' S S' : B) := whiskerLeftIso _ (tensorIdLeft S' S (braid R' R)) ≪≫ whiskerRightIso (cyclicShiftViaLowerTailPair₆₀Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₆₀x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerTailPair₆₀Y R R' S S') _ ≪≫ whiskerLeftIso _ (tensorIdLeft S' S (braid R' R))

theorem viaLowerTailPair₆₀_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₆₀ R R' S S' = cyclicShiftViaLowerTailPair₆₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- SL-L at `(S', S, syllepsis R R')`, backwards — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₀₄g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailF₉₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (whiskerRightIso (cyclicShiftViaLowerTailD₁₁₇ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S)) (whiskerRightIso (tensorLeftIso₆₆ S' (breenFramedIsoMirror R' R S)) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R R')) (assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 S) (braid R' R)) ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₆₀ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₅ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
