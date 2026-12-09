import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Taildm

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 92

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 5: cancel pentagonator S' R S R' with step 82 (right, 3 runs)
* reduction step 6: cancel whiskerLeftEquivUnit S' (assocUnit R S R') with step 81 (right, 3 runs)

Continued in Taildo.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₉₉_eq_F₁₅₅g (R R' S S' : B) : cyclicShiftViaLowerTailL₄₉₉ R R' S S' = cyclicShiftViaLowerTailF₁₅₅g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₉₉ cyclicShiftViaLowerTailF₁₅₅g cyclicShiftViaLowerTailL₄₉₈ cyclicShiftViaLowerTailPair₉₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 5. -/
def cyclicShiftViaLowerTailF₁₅₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₉₅x R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₅₅g_eq_F₁₅₅ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₅g R R' S S' = cyclicShiftViaLowerTailF₁₅₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₅g cyclicShiftViaLowerTailF₁₅₅
  rw [viaLowerTailPair₉₅_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₁₇ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R') (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R S R')).symm) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₆₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₃₁₂` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₀ (R R' S S' : B) :
    assoc (S' ⊗ R) S R' ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≅
      (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentagonator S' R S R').symm) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) ≪⊗≫
    whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerTailSeg₃₁₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₃₁₂_eq_L₅₀₀ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₂ R R' S S' = cyclicShiftViaLowerTailL₅₀₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₁₂ cyclicShiftViaLowerTailL₅₀₀ cyclicShiftViaLowerTailSeg₃₁₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₃₁₃` with `Seg₃₁₂` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₁ (R R' S S' : B) :
    (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ assoc (S' ⊗ R) S R' ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerTailL₅₀₀ R R' S S') (assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₃₁₃_eq_L₅₀₁ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₃ R R' S S' = cyclicShiftViaLowerTailL₅₀₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₁₃ cyclicShiftViaLowerTailL₅₀₁
  rw [viaLowerTailSeg₃₁₂_eq_L₅₀₀]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₁₈ (R R' S S' : B) :
    (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₁₇ R R' S S') (assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₁ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₃₁₃` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₂ (R R' S S' : B) :
    (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ assoc (S' ⊗ R) S R' ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso ((pentagonator S' R S R').symm) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₅₀₁_eq_L₅₀₂ (R R' S S' : B) : cyclicShiftViaLowerTailL₅₀₁ R R' S S' = cyclicShiftViaLowerTailL₅₀₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₅₀₁ cyclicShiftViaLowerTailL₅₀₂ cyclicShiftViaLowerTailL₅₀₀ cyclicShiftViaLowerTailSeg₃₁₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₃₁₃_eq_L₅₀₂_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₃ R R' S S' = cyclicShiftViaLowerTailL₅₀₂ R R' S S' := by
  rw [viaLowerTailSeg₃₁₃_eq_L₅₀₁, viaLowerTailL₅₀₁_eq_L₅₀₂]

/-- `F₁₅₅` with `Seg₃₁₃` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₉₅x R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailL₅₀₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₅₅_eq_L₅₀₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₅ R R' S S' = cyclicShiftViaLowerTailL₅₀₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₅ cyclicShiftViaLowerTailL₅₀₃
  rw [viaLowerTailSeg₃₁₃_eq_L₅₀₂_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₄₃ (R R' S S' : B) := (pentagonator S' R S R') ≪≫ ((pentagonator S' R S R').symm)

theorem viaLowerTailPairC₄₃_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₄₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₅₆g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₉₂Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerTailPairC₄₃ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₅₀₃_eq_F₁₅₆g (R R' S S' : B) : cyclicShiftViaLowerTailL₅₀₃ R R' S S' = cyclicShiftViaLowerTailF₁₅₆g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₅₀₃ cyclicShiftViaLowerTailF₁₅₆g cyclicShiftViaLowerTailPair₉₅x cyclicShiftViaLowerTailL₅₀₂ cyclicShiftViaLowerTailPairC₄₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 5. -/
def cyclicShiftViaLowerTailF₁₅₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₉₂Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₅₆g_eq_F₁₅₆ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₆g R R' S S' = cyclicShiftViaLowerTailF₁₅₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₆g cyclicShiftViaLowerTailF₁₅₆
  rw [viaLowerTailPairC₄₃_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₁₉ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R')) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid R S') S R').symm (assocInv (S' ⊗ R) S R') ≪≫ assocInvNat (braid R S') (𝟙 S) (𝟙 R')).symm) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S)) (whiskerRightIso ((whiskerLeftIso (assocInv R S' (R' ⊗ S)) (tensorIdLeft R S' (braid R' S)).symm ≪≫ (assocInvNat (𝟙 R) (𝟙 S') (braid R' S)).symm).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (assocNat (𝟙 S') (braid R S) (𝟙 R')) ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ((𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₃₁₄` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₄ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₉ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₃₁₄_eq_L₅₀₄ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₄ R R' S S' = cyclicShiftViaLowerTailL₅₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₁₄ cyclicShiftViaLowerTailL₅₀₄ cyclicShiftViaLowerTailSeg₃₁₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₃₁₅` with `Seg₃₁₄` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₅ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₅₀₄ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₉₀Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₁₁₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₃₁₅_eq_L₅₀₅ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₅ R R' S S' = cyclicShiftViaLowerTailL₅₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₁₅ cyclicShiftViaLowerTailL₅₀₅
  rw [viaLowerTailSeg₃₁₄_eq_L₅₀₄]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₉₆ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerLeftEquivUnit S' (assocUnit R S R'))) ≪≫ whiskerRightIso (cyclicShiftViaLowerTailPair₉₀Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₉₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerTailPair₉₀Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerLeftEquivUnit S' (assocUnit R S R')))

theorem viaLowerTailPair₉₆_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₉₆ R R' S S' = cyclicShiftViaLowerTailPair₉₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₅₇g (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₁₉ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₉₆ R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₁₁₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₅₀₅_eq_F₁₅₇g (R R' S S' : B) : cyclicShiftViaLowerTailL₅₀₅ R R' S S' = cyclicShiftViaLowerTailF₁₅₇g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₅₀₅ cyclicShiftViaLowerTailF₁₅₇g cyclicShiftViaLowerTailL₅₀₄ cyclicShiftViaLowerTailPair₉₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 6. -/
def cyclicShiftViaLowerTailF₁₅₇ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₁₉ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₉₆x R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₁₁₃ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₅₇g_eq_F₁₅₇ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₇g R R' S S' = cyclicShiftViaLowerTailF₁₅₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₇g cyclicShiftViaLowerTailF₁₅₇
  rw [viaLowerTailPair₉₆_eq]

theorem viaLowerTailSeg₃₁₅_eq_F₁₅₇_d (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₅ R R' S S' = cyclicShiftViaLowerTailF₁₅₇ R R' S S' := by
  rw [viaLowerTailSeg₃₁₅_eq_L₅₀₅, viaLowerTailL₅₀₅_eq_F₁₅₇g, viaLowerTailF₁₅₇g_eq_F₁₅₇]

/-- `Seg₃₁₆` with `Seg₃₁₅` replaced by `F₁₅₇`. -/
def cyclicShiftViaLowerTailD₂₈₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftViaLowerTailF₁₅₇ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₃₁₆_eq_D₂₈₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₁₆ R R' S S' = cyclicShiftViaLowerTailD₂₈₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₁₆ cyclicShiftViaLowerTailD₂₈₉
  rw [viaLowerTailSeg₃₁₅_eq_F₁₅₇_d]

/-- `F₁₅₆` with `Seg₃₁₆` replaced by `D₂₈₉`. -/
def cyclicShiftViaLowerTailD₂₉₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailD₂₈₉ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₉₂Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₅₆_eq_D₂₉₀ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₆ R R' S S' = cyclicShiftViaLowerTailD₂₉₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₆ cyclicShiftViaLowerTailD₂₉₀
  rw [viaLowerTailSeg₃₁₆_eq_D₂₈₉]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₉₇ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₁₁₃ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₉₇x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₁₁₃ R R' S S')) ≪≫ whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) _

theorem viaLowerTailPair₉₇_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₉₇ R R' S S' = cyclicShiftViaLowerTailPair₉₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 6 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₅₈g (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₁₉ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₉₀Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerTailPair₉₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₁₅₇_eq_F₁₅₈g (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₇ R R' S S' = cyclicShiftViaLowerTailF₁₅₈g R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₇ cyclicShiftViaLowerTailF₁₅₈g cyclicShiftViaLowerTailPair₉₆x cyclicShiftViaLowerTailPair₉₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 6. -/
def cyclicShiftViaLowerTailF₁₅₈ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₁₉ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₉₀Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerTailPair₉₇x R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₅₈g_eq_F₁₅₈ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₈g R R' S S' = cyclicShiftViaLowerTailF₁₅₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₅₈g cyclicShiftViaLowerTailF₁₅₈
  rw [viaLowerTailPair₉₇_eq]

theorem viaLowerTailF₁₅₇_eq_F₁₅₈_d (R R' S S' : B) : cyclicShiftViaLowerTailF₁₅₇ R R' S S' = cyclicShiftViaLowerTailF₁₅₈ R R' S S' := by
  rw [viaLowerTailF₁₅₇_eq_F₁₅₈g, viaLowerTailF₁₅₈g_eq_F₁₅₈]

/-- `D₂₈₉` with `F₁₅₇` replaced by `F₁₅₈`. -/
def cyclicShiftViaLowerTailD₂₉₁ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₁₉₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S) (whiskerRightIso (cyclicShiftViaLowerTailF₁₅₈ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₂₈₉_eq_D₂₉₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₂₈₉ R R' S S' = cyclicShiftViaLowerTailD₂₉₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₂₈₉ cyclicShiftViaLowerTailD₂₉₁
  rw [viaLowerTailF₁₅₇_eq_F₁₅₈_d]

/-- `D₂₉₀` with `D₂₈₉` replaced by `D₂₉₁`. -/
def cyclicShiftViaLowerTailD₂₉₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailD₂₉₁ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPair₉₂Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₁₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₂₉₀_eq_D₂₉₂ (R R' S S' : B) : cyclicShiftViaLowerTailD₂₉₀ R R' S S' = cyclicShiftViaLowerTailD₂₉₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₂₉₀ cyclicShiftViaLowerTailD₂₉₂
  rw [viaLowerTailD₂₈₉_eq_D₂₉₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₃₂₀ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₁₉ R R' S S') (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₉₀Y R R' S S') (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R')) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerTailSeg₁₁₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- `F₁₅₈` cut into segments. -/
def cyclicShiftViaLowerTailL₅₀₆ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₃₂₀ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ ((𝟙 S' ⊗ₘ 𝟙 R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
