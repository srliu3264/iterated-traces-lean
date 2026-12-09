import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailfu

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 152

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 26: cancel (assocUnit (R ⊗ S) S' R').symm with step 13 (right, 1 runs)
* reduction step 27: cancel (assocUnit R S (S' ⊗ R')).symm with step 12 (right, 1 runs)

Continued in Tailfw.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₇₃_eq_L₉₇₄ (R R' S S' : B) : cyclicShiftViaLowerTailL₉₇₃ R R' S S' = cyclicShiftViaLowerTailL₉₇₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₇₃ cyclicShiftViaLowerTailL₉₇₄ cyclicShiftViaLowerTailL₉₇₂ cyclicShiftViaLowerTailSeg₅₇₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₅₆₉_eq_L₉₇₄_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₆₉ R R' S S' = cyclicShiftViaLowerTailL₉₇₄ R R' S S' := by
  rw [viaLowerTailSeg₅₆₉_eq_L₉₇₃, viaLowerTailL₉₇₃_eq_L₉₇₄]

/-- `D₅₂₂` with `Seg₅₆₉` cut into segments. -/
def cyclicShiftViaLowerTailL₉₇₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailL₉₆₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (Iso.refl ((𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R')) ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailL₉₇₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₉₆₉_eq_L₉₇₅ (R R' S S' : B) : cyclicShiftViaLowerTailL₉₆₉ R R' S S' = cyclicShiftViaLowerTailL₉₇₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₆₉ cyclicShiftViaLowerTailL₉₇₅
  rw [viaLowerTailSeg₅₆₉_eq_L₉₇₄_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₉₄ (R R' S S' : B) := ((assocUnit (R ⊗ S) S' R').symm) ≪≫ (assocUnit (R ⊗ S) S' R')

theorem viaLowerTailPairC₉₄_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₉₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction, after the mate readings, reduction step 26 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₃₁₈g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₅₇₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerTailPairC₉₄ R R' S S') (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₇₅_eq_F₃₁₈g (R R' S S' : B) : cyclicShiftViaLowerTailL₉₇₅ R R' S S' = cyclicShiftViaLowerTailF₃₁₈g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₇₅ cyclicShiftViaLowerTailF₃₁₈g cyclicShiftViaLowerTailL₉₆₈ cyclicShiftViaLowerTailL₉₇₄ cyclicShiftViaLowerTailPairC₉₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction, after the mate readings, reduction step 26. -/
def cyclicShiftViaLowerTailF₃₁₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₅₇₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R')) (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₃₁₈g_eq_F₃₁₈ (R R' S S' : B) : cyclicShiftViaLowerTailF₃₁₈g R R' S S' = cyclicShiftViaLowerTailF₃₁₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₃₁₈g cyclicShiftViaLowerTailF₃₁₈
  rw [viaLowerTailPairC₉₄_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₅₇₅ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R (S ⊗ S') R').symm) ((𝟙 R ⊗ₘ assoc S S' R')) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R S S') R').symm) (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R'))) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (pentagonator R S S' R') ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₀` cut into segments. -/
def cyclicShiftViaLowerTailL₉₇₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₅ R R' S S') (assocInv R S (S' ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((assocUnit R S (S' ⊗ R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₅₇₀_eq_L₉₇₆ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₀ R R' S S' = cyclicShiftViaLowerTailL₉₇₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₇₀ cyclicShiftViaLowerTailL₉₇₆ cyclicShiftViaLowerTailSeg₅₇₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₅₇₁` with `Seg₅₇₀` cut into segments. -/
def cyclicShiftViaLowerTailL₉₇₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc S S' R')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) (assocInv R S (S' ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailL₉₇₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₅₇₁_eq_L₉₇₇ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₁ R R' S S' = cyclicShiftViaLowerTailL₉₇₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₇₁ cyclicShiftViaLowerTailL₉₇₇
  rw [viaLowerTailSeg₅₇₀_eq_L₉₇₆]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₅₇₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 R ⊗ₘ assoc S S' R')) (whiskerLeftEquivCounit R (whiskerLeftEquivCounit S (syllepsis S' R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₅ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₁` cut into segments. -/
def cyclicShiftViaLowerTailL₉₇₈ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₆ R R' S S') (assocInv R S (S' ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') ((assocUnit R S (S' ⊗ R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₇₇_eq_L₉₇₈ (R R' S S' : B) : cyclicShiftViaLowerTailL₉₇₇ R R' S S' = cyclicShiftViaLowerTailL₉₇₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₇₇ cyclicShiftViaLowerTailL₉₇₈ cyclicShiftViaLowerTailL₉₇₆ cyclicShiftViaLowerTailSeg₅₇₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₅₇₁_eq_L₉₇₈_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₁ R R' S S' = cyclicShiftViaLowerTailL₉₇₈ R R' S S' := by
  rw [viaLowerTailSeg₅₇₁_eq_L₉₇₇, viaLowerTailL₉₇₇_eq_L₉₇₈]

/-- `Seg₅₇₂` with `Seg₅₇₁` cut into segments. -/
def cyclicShiftViaLowerTailL₉₇₉ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₉₇₈ R R' S S') (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailSeg₅₆₀ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₅₇₂_eq_L₉₇₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₂ R R' S S' = cyclicShiftViaLowerTailL₉₇₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₇₂ cyclicShiftViaLowerTailL₉₇₉
  rw [viaLowerTailSeg₅₇₁_eq_L₉₇₈_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₁₉₀ (R R' S S' : B) := whiskerRightIso ((assocUnit R S (S' ⊗ R')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailSeg₅₆₀ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₁₉₀x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailSeg₅₆₀ R R' S S')) ≪≫ whiskerRightIso ((assocUnit R S (S' ⊗ R')).symm) _

theorem viaLowerTailPair₁₉₀_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₁₉₀ R R' S S' = cyclicShiftViaLowerTailPair₁₉₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction, after the mate readings, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₃₁₉g (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₆ R R' S S') (assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (cyclicShiftViaLowerTailPair₁₉₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₇₉_eq_F₃₁₉g (R R' S S' : B) : cyclicShiftViaLowerTailL₉₇₉ R R' S S' = cyclicShiftViaLowerTailF₃₁₉g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₇₉ cyclicShiftViaLowerTailF₃₁₉g cyclicShiftViaLowerTailL₉₇₈ cyclicShiftViaLowerTailPair₁₉₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction, after the mate readings, reduction step 27. -/
def cyclicShiftViaLowerTailF₃₁₉ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₆ R R' S S') (assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (cyclicShiftViaLowerTailPair₁₉₀x R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₃₁₉g_eq_F₃₁₉ (R R' S S' : B) : cyclicShiftViaLowerTailF₃₁₉g R R' S S' = cyclicShiftViaLowerTailF₃₁₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₃₁₉g cyclicShiftViaLowerTailF₃₁₉
  rw [viaLowerTailPair₁₉₀_eq]

theorem viaLowerTailSeg₅₇₂_eq_F₃₁₉_d (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₂ R R' S S' = cyclicShiftViaLowerTailF₃₁₉ R R' S S' := by
  rw [viaLowerTailSeg₅₇₂_eq_L₉₇₉, viaLowerTailL₉₇₉_eq_F₃₁₉g, viaLowerTailF₃₁₉g_eq_F₃₁₉]

/-- `F₃₁₈` with `Seg₅₇₂` replaced by `F₃₁₉`. -/
def cyclicShiftViaLowerTailD₅₂₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailF₃₁₉ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R')) (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₃₁₈_eq_D₅₂₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₃₁₈ R R' S S' = cyclicShiftViaLowerTailD₅₂₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₃₁₈ cyclicShiftViaLowerTailD₅₂₃
  rw [viaLowerTailSeg₅₇₂_eq_F₃₁₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₅₇₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₆ R R' S S') (assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailSeg₅₆₀ R R' S S') ≪⊗≫
    Iso.refl _

/-- `F₃₁₉` cut into segments. -/
def cyclicShiftViaLowerTailL₉₈₀ (R R' S S' : B) :
    (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (whiskerRightIso ((assocUnit R S (S' ⊗ R')).symm) (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₃₁₉_eq_L₉₈₀ (R R' S S' : B) : cyclicShiftViaLowerTailF₃₁₉ R R' S S' = cyclicShiftViaLowerTailL₉₈₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₃₁₉ cyclicShiftViaLowerTailL₉₈₀ cyclicShiftViaLowerTailPair₁₉₀x cyclicShiftViaLowerTailSeg₅₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₅₂₃` with `F₃₁₉` cut into segments. -/
def cyclicShiftViaLowerTailL₉₈₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailL₉₈₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R')) (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₅₂₃_eq_L₉₈₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₅₂₃ R R' S S' = cyclicShiftViaLowerTailL₉₈₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₅₂₃ cyclicShiftViaLowerTailL₉₈₁
  rw [viaLowerTailF₃₁₉_eq_L₉₈₀]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₅₇₈ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≅
      (𝟙 R ⊗ₘ assoc S S' R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) ((pentagonator R S S' R').symm) ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S S') R') (assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R'))) ≪⊗≫
    whiskerRightIso (assocCounit R (S ⊗ S') R') ((𝟙 R ⊗ₘ assoc S S' R')) ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₃` cut into segments. -/
def cyclicShiftViaLowerTailL₉₈₂ (R R' S S' : B) :
    assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≅
      (𝟙 R ⊗ₘ assoc S S' R') ≫ assocInv R S (S' ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (assocUnit R S (S' ⊗ R')) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₈ R R' S S') (assocInv R S (S' ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₅₇₃_eq_L₉₈₂ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₃ R R' S S' = cyclicShiftViaLowerTailL₉₈₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₇₃ cyclicShiftViaLowerTailL₉₈₂ cyclicShiftViaLowerTailSeg₅₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₅₇₄` with `Seg₅₇₃` cut into segments. -/
def cyclicShiftViaLowerTailL₉₈₃ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftViaLowerTailL₉₈₂ R R' S S') (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₅₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((assocCounit R R' (S ⊗ S')).symm) ((𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₅₇₄_eq_L₉₈₃ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₄ R R' S S' = cyclicShiftViaLowerTailL₉₈₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₇₄ cyclicShiftViaLowerTailL₉₈₃
  rw [viaLowerTailSeg₅₇₃_eq_L₉₈₂]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₅₇₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assoc R S (S' ⊗ R') ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₅₇₈ R R' S S') (assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₅₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S))) (whiskerRightIso ((assocCounit R R' (S ⊗ S')).symm) ((𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₄` cut into segments. -/
def cyclicShiftViaLowerTailL₉₈₄ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (whiskerRightIso (assocUnit R S (S' ⊗ R')) (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₈₃_eq_L₉₈₄ (R R' S S' : B) : cyclicShiftViaLowerTailL₉₈₃ R R' S S' = cyclicShiftViaLowerTailL₉₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₈₃ cyclicShiftViaLowerTailL₉₈₄ cyclicShiftViaLowerTailL₉₈₂ cyclicShiftViaLowerTailSeg₅₇₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₅₇₄_eq_L₉₈₄_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₇₄ R R' S S' = cyclicShiftViaLowerTailL₉₈₄ R R' S S' := by
  rw [viaLowerTailSeg₅₇₄_eq_L₉₈₃, viaLowerTailL₉₈₃_eq_L₉₈₄]

/-- `D₅₂₃` with `Seg₅₇₄` cut into segments. -/
def cyclicShiftViaLowerTailL₉₈₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailL₉₈₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc (R ⊗ S) S' R' ≫ assocInv (R ⊗ S) S' R')) (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailL₉₈₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₉₈₁_eq_L₉₈₅ (R R' S S' : B) : cyclicShiftViaLowerTailL₉₈₁ R R' S S' = cyclicShiftViaLowerTailL₉₈₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₈₁ cyclicShiftViaLowerTailL₉₈₅
  rw [viaLowerTailSeg₅₇₄_eq_L₉₈₄_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₉₅ (R R' S S' : B) := ((assocUnit R S (S' ⊗ R')).symm) ≪≫ (assocUnit R S (S' ⊗ R'))

theorem viaLowerTailPairC₉₅_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₉₅ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction, after the mate readings, reduction step 27 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₃₂₀g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailF₂₆₉ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₅₇₇ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R')) ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S) S' R') (whiskerRightIso (cyclicShiftViaLowerTailPairC₉₅ R R' S S') (assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₇₉ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
