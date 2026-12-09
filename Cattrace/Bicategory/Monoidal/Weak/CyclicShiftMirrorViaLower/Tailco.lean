import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailcn

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 67

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`, BrickKillYangBaxterTransport): s3's Yang–Baxter cell `tensorLeftIso₆₆ S' (breenFramedIsoMirror R R' S)` followed by the kill of `ν_{R,R'}` in the slot `S' ⊗ (S ⊗ −)` is `tensorLeftIso₆₆ S' (breenFramedIsoMirror R' R S).symm` followed by the kill in the slot `S' ⊗ (− ⊗ S)` (R3 of the proof); the new Yang–Baxter cell cancels N2's (R4). Before: the kill `a• a ⟹ 1` of N2's slide path is exchanged behind the nested kill and slid across the letter `S' ⊗ a_{S,R,R'}` (a triangle identity), which makes it the brick's closing cell

Continued in Tailcp.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem viaLowerTailSeg₄₁_eq_L₃₁₃_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₄₁ R R' S S' = cyclicShiftViaLowerTailL₃₁₃ R R' S S' := by
  rw [viaLowerTailSeg₄₁_eq_L₃₁₂, viaLowerTailL₃₁₂_eq_L₃₁₃]

/-- `Seg₁₀₀` with `Seg₄₁` cut into segments. -/
def cyclicShiftViaLowerTailL₃₁₄ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≅
      (braid R S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailSeg₂₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₃₁₃ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₁₀₀_eq_L₃₁₄ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₀₀ R R' S S' = cyclicShiftViaLowerTailL₃₁₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₀₀ cyclicShiftViaLowerTailL₃₁₄
  rw [viaLowerTailSeg₄₁_eq_L₃₁₃_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₀₆ (R R' S S' : B) :
    (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≅
      assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailSeg₂₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₃ R R' S S') (((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₀` cut into segments. -/
def cyclicShiftViaLowerTailL₃₁₅ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≅
      (braid R S' ⊗ₘ (𝟙 R' ⊗ₘ 𝟙 S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (cyclicShiftViaLowerTailSeg₂₀₆ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₅ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₁₄_eq_L₃₁₅ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₁₄ R R' S S' = cyclicShiftViaLowerTailL₃₁₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₁₄ cyclicShiftViaLowerTailL₃₁₅ cyclicShiftViaLowerTailL₃₁₃ cyclicShiftViaLowerTailSeg₂₀₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₁₀₀_eq_L₃₁₅_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₀₀ R R' S S' = cyclicShiftViaLowerTailL₃₁₅ R R' S S' := by
  rw [viaLowerTailSeg₁₀₀_eq_L₃₁₄, viaLowerTailL₃₁₄_eq_L₃₁₅]

/-- `Pair₆₁Y` with `Seg₁₀₀` cut into segments. -/
def cyclicShiftViaLowerTailL₃₁₆ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailD₂₁₉ R R' S S') ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailL₃₁₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₁₆₆ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (braidInterchange R R' S' S) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerLeftEquivCounit S' (assocCounit S R' R)) ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailPair₆₁Y_eq_L₃₁₆ (R R' S S' : B) : cyclicShiftViaLowerTailPair₆₁Y R R' S S' = cyclicShiftViaLowerTailL₃₁₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailPair₆₁Y cyclicShiftViaLowerTailL₃₁₆
  rw [viaLowerTailSeg₁₀₀_eq_L₃₁₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₀₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≅
      assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₂₁₉ R R' S S') ((assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₆ R R' S S' ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₀₈ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₅ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₁₆₆ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (braidInterchange R R' S' S) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerLeftEquivCounit S' (assocCounit S R' R)) ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- `Pair₆₁Y` cut into segments. -/
def cyclicShiftViaLowerTailL₃₁₇ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₁₆_eq_L₃₁₇ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₁₆ R R' S S' = cyclicShiftViaLowerTailL₃₁₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₁₆ cyclicShiftViaLowerTailL₃₁₇ cyclicShiftViaLowerTailL₃₁₅ cyclicShiftViaLowerTailSeg₂₀₇ cyclicShiftViaLowerTailSeg₂₀₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailPair₆₁Y_eq_L₃₁₇_cut (R R' S S' : B) : cyclicShiftViaLowerTailPair₆₁Y R R' S S' = cyclicShiftViaLowerTailL₃₁₇ R R' S S' := by
  rw [viaLowerTailPair₆₁Y_eq_L₃₁₆, viaLowerTailL₃₁₆_eq_L₃₁₇]

/-- `Seg₁₉₉` with `Pair₆₁Y` cut into segments. -/
def cyclicShiftViaLowerTailL₃₁₈ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailL₃₀₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₃₁₇ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₃₁₀_eq_L₃₁₈ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₁₀ R R' S S' = cyclicShiftViaLowerTailL₃₁₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₁₀ cyclicShiftViaLowerTailL₃₁₈
  rw [viaLowerTailPair₆₁Y_eq_L₃₁₇_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₆₂ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) (whiskerLeftEquivCounit S' (assocCounit S R R'))) ≪≫ whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₇ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₆₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₇ R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) (whiskerLeftEquivCounit S' (assocCounit S R R')))

theorem viaLowerTailPair₆₂_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₆₂ R R' S S' = cyclicShiftViaLowerTailPair₆₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The kill `S' ⊗ (a• a ⟹ 1)` at `(S, R, R')` moved behind the nested kill of `ν_{R,R'}` — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₀₆g (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₂₀₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailPair₆₂ R R' S S') (assocInv S' S (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₈ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₁₈_eq_F₁₀₆g (R R' S S' : B) : cyclicShiftViaLowerTailL₃₁₈ R R' S S' = cyclicShiftViaLowerTailF₁₀₆g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₁₈ cyclicShiftViaLowerTailF₁₀₆g cyclicShiftViaLowerTailL₃₀₉ cyclicShiftViaLowerTailL₃₁₇ cyclicShiftViaLowerTailPair₆₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The kill `S' ⊗ (a• a ⟹ 1)` at `(S, R, R')` moved behind the nested kill of `ν_{R,R'}`. -/
def cyclicShiftViaLowerTailF₁₀₆ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₂₀₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailPair₆₂x R R' S S') (assocInv S' S (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₈ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₀₆g_eq_F₁₀₆ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₀₆g R R' S S' = cyclicShiftViaLowerTailF₁₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₀₆g cyclicShiftViaLowerTailF₁₀₆
  rw [viaLowerTailPair₆₂_eq]

theorem viaLowerTailSeg₁₉₉_eq_F₁₀₆_d (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₉₉ R R' S S' = cyclicShiftViaLowerTailF₁₀₆ R R' S S' := by
  rw [viaLowerTailSeg₁₉₉_eq_L₃₁₀, viaLowerTailL₃₁₀_eq_L₃₁₈, viaLowerTailL₃₁₈_eq_F₁₀₆g, viaLowerTailF₁₀₆g_eq_F₁₀₆]

/-- `L₃₀₈` with `Seg₁₉₉` replaced by `F₁₀₆`. -/
def cyclicShiftViaLowerTailD₂₄₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailF₁₀₆ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₀ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₃₀₈_eq_D₂₄₆ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₀₈ R R' S S' = cyclicShiftViaLowerTailD₂₄₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₀₈ cyclicShiftViaLowerTailD₂₄₆
  rw [viaLowerTailSeg₁₉₉_eq_F₁₀₆_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₀₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≅
      assoc S' R (R' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S) (pentagonator S' R R' S) ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ R) R' S) (assoc S' R (R' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₁₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    (assocNat (𝟙 S') (𝟙 R) (braid R' S)).symm ≪⊗≫
    whiskerRightIso (tensorIdLeft S' R (braid R' S)) (assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Seg₁₆₆` cut into segments. -/
def cyclicShiftViaLowerTailL₃₁₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₉ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₁₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₁₆₆_eq_L₃₁₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₁₆₆ R R' S S' = cyclicShiftViaLowerTailL₃₁₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₁₆₆ cyclicShiftViaLowerTailL₃₁₉ cyclicShiftViaLowerTailSeg₂₀₉ cyclicShiftViaLowerTailSeg₂₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₂₀₈` with `Seg₁₆₆` cut into segments. -/
def cyclicShiftViaLowerTailL₃₂₀ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₅ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailL₃₁₉ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (braidInterchange R R' S' S) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerLeftEquivCounit S' (assocCounit S R' R)) ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₂₀₈_eq_L₃₂₀ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₀₈ R R' S S' = cyclicShiftViaLowerTailL₃₂₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₀₈ cyclicShiftViaLowerTailL₃₂₀
  rw [viaLowerTailSeg₁₆₆_eq_L₃₁₉]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₁₁ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≅
      (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc S' R (R' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₅ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) ≪⊗≫
    whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailSeg₂₀₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₁₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₁₀ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (braidInterchange R R' S' S) (assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerLeftEquivCounit S' (assocCounit S R' R)) ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₂₀₈` cut into segments. -/
def cyclicShiftViaLowerTailL₃₂₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₁₁ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₁₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₃₂₀_eq_L₃₂₁ (R R' S S' : B) : cyclicShiftViaLowerTailL₃₂₀ R R' S S' = cyclicShiftViaLowerTailL₃₂₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₃₂₀ cyclicShiftViaLowerTailL₃₂₁ cyclicShiftViaLowerTailL₃₁₉ cyclicShiftViaLowerTailSeg₂₁₁ cyclicShiftViaLowerTailSeg₂₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₂₀₈_eq_L₃₂₁_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₀₈ R R' S S' = cyclicShiftViaLowerTailL₃₂₁ R R' S S' := by
  rw [viaLowerTailSeg₂₀₈_eq_L₃₂₀, viaLowerTailL₃₂₀_eq_L₃₂₁]

/-- `F₁₀₆` with `Seg₂₀₈` cut into segments. -/
def cyclicShiftViaLowerTailL₃₂₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₂₀₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailPair₆₂x R R' S S') (assocInv S' S (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₃₂₁ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₀₆_eq_L₃₂₂ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₀₆ R R' S S' = cyclicShiftViaLowerTailL₃₂₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₀₆ cyclicShiftViaLowerTailL₃₂₂
  rw [viaLowerTailSeg₂₀₈_eq_L₃₂₁_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₆₃ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) (whiskerLeftEquivCounit S' (assocCounit S R R'))) ≪≫ whiskerRightIso (cyclicShiftViaLowerTailSeg₂₁₁ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₆₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerTailSeg₂₁₁ R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R))) (whiskerLeftEquivCounit S' (assocCounit S R R')))

theorem viaLowerTailPair₆₃_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₆₃ R R' S S' = cyclicShiftViaLowerTailPair₆₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The kill `S' ⊗ (a• a ⟹ 1)` at `(S, R, R')` moved behind the nested kill of `ν_{R,R'}` — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₀₇g (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₂₀₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R' R) ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ (𝟙 S' ⊗ₘ assocInv S R R') ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailPair₆₃ R R' S S') (assocInv S' S (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₁₂ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R' R)) ≫ assocInv S' S (R ⊗ R')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
