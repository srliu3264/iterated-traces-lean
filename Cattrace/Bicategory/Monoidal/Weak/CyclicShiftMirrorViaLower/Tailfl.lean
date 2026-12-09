import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailfk

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 142

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 11: cancel (assocUnit R S' (S ⊗ R')).symm with step 27 (right, 1 runs)
* reduction step 12: cancel (assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm with step 32 (right, 1 runs)

Continued in Tailfm.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₅₂₈_eq_L₈₉₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₂₈ R R' S S' = cyclicShiftViaLowerTailL₈₉₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₂₈ cyclicShiftViaLowerTailL₈₉₉ cyclicShiftViaLowerTailSeg₅₃₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₅₃₄` with `Seg₅₂₈` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₀ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailL₈₉₇ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S S' R R').symm) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftViaLowerTailL₈₉₉ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₈₉₈_eq_L₉₀₀ (R R' S S' : B) : cyclicShiftViaLowerTailL₈₉₈ R R' S S' = cyclicShiftViaLowerTailL₉₀₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₈₉₈ cyclicShiftViaLowerTailL₉₀₀
  rw [viaLowerTailSeg₅₂₈_eq_L₈₉₉]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerTailPair₁₇₂Y (R R' S S' : B) :
    (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (assocUnit S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S S' R R').symm) (assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₅₃₈ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₁₇₂ (R R' S S' : B) := whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftViaLowerTailPair₁₇₂Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₁₇₂x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftViaLowerTailPair₁₇₂Y R R' S S') ≪≫ whiskerRightIso ((assocUnit R S' (S ⊗ R')).symm) _

theorem viaLowerTailPair₁₇₂_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₁₇₂ R R' S S' = cyclicShiftViaLowerTailPair₁₇₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction, after the mate readings, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₈₂g (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (cyclicShiftViaLowerTailPair₁₇₂ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (whiskerRightIso (assocUnit R S' (S ⊗ R')) (assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₀₀_eq_F₂₈₂g (R R' S S' : B) : cyclicShiftViaLowerTailL₉₀₀ R R' S S' = cyclicShiftViaLowerTailF₂₈₂g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₀₀ cyclicShiftViaLowerTailF₂₈₂g cyclicShiftViaLowerTailL₈₉₇ cyclicShiftViaLowerTailL₈₉₉ cyclicShiftViaLowerTailPair₁₇₂ cyclicShiftViaLowerTailPair₁₇₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction, after the mate readings, reduction step 11. -/
def cyclicShiftViaLowerTailF₂₈₂ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (cyclicShiftViaLowerTailPair₁₇₂x R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (whiskerRightIso (assocUnit R S' (S ⊗ R')) (assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₈₂g_eq_F₂₈₂ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₂g R R' S S' = cyclicShiftViaLowerTailF₂₈₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₂g cyclicShiftViaLowerTailF₂₈₂
  rw [viaLowerTailPair₁₇₂_eq]

theorem viaLowerTailSeg₅₃₄_eq_F₂₈₂_d (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₃₄ R R' S S' = cyclicShiftViaLowerTailF₂₈₂ R R' S S' := by
  rw [viaLowerTailSeg₅₃₄_eq_L₈₉₈, viaLowerTailL₈₉₈_eq_L₉₀₀, viaLowerTailL₉₀₀_eq_F₂₈₂g, viaLowerTailF₂₈₂g_eq_F₂₈₂]

/-- `D₄₈₃` with `Seg₅₃₄` replaced by `F₂₈₂`. -/
def cyclicShiftViaLowerTailD₄₈₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailF₂₈₂ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailF₂₈₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₄₈₃_eq_D₄₈₄ (R R' S S' : B) : cyclicShiftViaLowerTailD₄₈₃ R R' S S' = cyclicShiftViaLowerTailD₄₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₄₈₃ cyclicShiftViaLowerTailD₄₈₄
  rw [viaLowerTailSeg₅₃₄_eq_F₂₈₂_d]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₈₁ (R R' S S' : B) := ((assocUnit R S' (S ⊗ R')).symm) ≪≫ (assocUnit R S' (S ⊗ R'))

theorem viaLowerTailPairC₈₁_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₈₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction, after the mate readings, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₈₃g (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) (cyclicShiftViaLowerTailPair₁₇₂Y R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftViaLowerTailPairC₈₁ R R' S S') (assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₂₈₂_eq_F₂₈₃g (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₂ R R' S S' = cyclicShiftViaLowerTailF₂₈₃g R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₂ cyclicShiftViaLowerTailF₂₈₃g cyclicShiftViaLowerTailPair₁₇₂x cyclicShiftViaLowerTailPairC₈₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction, after the mate readings, reduction step 11. -/
def cyclicShiftViaLowerTailF₂₈₃ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) (cyclicShiftViaLowerTailPair₁₇₂Y R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S)) (whiskerRightIso (Iso.refl (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R'))) (assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₈₃g_eq_F₂₈₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₃g R R' S S' = cyclicShiftViaLowerTailF₂₈₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₃g cyclicShiftViaLowerTailF₂₈₃
  rw [viaLowerTailPairC₈₁_eq]

theorem viaLowerTailF₂₈₂_eq_F₂₈₃_d (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₂ R R' S S' = cyclicShiftViaLowerTailF₂₈₃ R R' S S' := by
  rw [viaLowerTailF₂₈₂_eq_F₂₈₃g, viaLowerTailF₂₈₃g_eq_F₂₈₃]

/-- `D₄₈₄` with `F₂₈₂` replaced by `F₂₈₃`. -/
def cyclicShiftViaLowerTailD₄₈₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailF₂₈₃ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailF₂₈₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₄₈₄_eq_D₄₈₅ (R R' S S' : B) : cyclicShiftViaLowerTailD₄₈₄ R R' S S' = cyclicShiftViaLowerTailD₄₈₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₄₈₄ cyclicShiftViaLowerTailD₄₈₅
  rw [viaLowerTailF₂₈₂_eq_F₂₈₃_d]

/-- `F₂₈₃` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₁ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) (assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) (cyclicShiftViaLowerTailPair₁₇₂Y R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₂₈₃_eq_L₉₀₁ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₃ R R' S S' = cyclicShiftViaLowerTailL₉₀₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₃ cyclicShiftViaLowerTailL₉₀₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₄₈₅` with `F₂₈₃` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailL₉₀₁ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailF₂₈₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₄₈₅_eq_L₉₀₂ (R R' S S' : B) : cyclicShiftViaLowerTailD₄₈₅ R R' S S' = cyclicShiftViaLowerTailL₉₀₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₄₈₅ cyclicShiftViaLowerTailL₉₀₂
  rw [viaLowerTailF₂₈₃_eq_L₉₀₁]

/-- `F₂₈₁` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₃ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S ≫ ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S ≫ ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R')) (whiskerRightIso ((pentRev R S' S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₃₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₂₈₁_eq_L₉₀₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₁ R R' S S' = cyclicShiftViaLowerTailL₉₀₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₁ cyclicShiftViaLowerTailL₉₀₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₄₈₅` with `F₂₈₁` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailL₉₀₁ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailL₉₀₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₉₀₂_eq_L₉₀₄ (R R' S S' : B) : cyclicShiftViaLowerTailL₉₀₂ R R' S S' = cyclicShiftViaLowerTailL₉₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₀₂ cyclicShiftViaLowerTailL₉₀₄
  rw [viaLowerTailF₂₈₁_eq_L₉₀₃]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerTailPair₁₇₃Y (R R' S S' : B) :
    assocInv R S' (S ⊗ R') ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R S' (S ⊗ R')) (cyclicShiftViaLowerTailPair₁₇₂Y R R' S S') ≪⊗≫
    whiskerRightIso ((pentRev R S' S R').symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₁₇₃ (R R' S S' : B) := whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) _ ≪≫ whiskerLeftIso _ (cyclicShiftViaLowerTailPair₁₇₃Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₁₇₃x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftViaLowerTailPair₁₇₃Y R R' S S') ≪≫ whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) _

theorem viaLowerTailPair₁₇₃_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₁₇₃ R R' S S' = cyclicShiftViaLowerTailPair₁₇₃x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction, after the mate readings, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₈₄g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailPair₁₇₃ R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₃₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₀₄_eq_F₂₈₄g (R R' S S' : B) : cyclicShiftViaLowerTailL₉₀₄ R R' S S' = cyclicShiftViaLowerTailF₂₈₄g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₀₄ cyclicShiftViaLowerTailF₂₈₄g cyclicShiftViaLowerTailL₉₀₁ cyclicShiftViaLowerTailL₉₀₃ cyclicShiftViaLowerTailPair₁₇₃ cyclicShiftViaLowerTailPair₁₇₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction, after the mate readings, reduction step 12. -/
def cyclicShiftViaLowerTailF₂₈₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailPair₁₇₃x R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₃₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₈₄g_eq_F₂₈₄ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₄g R R' S S' = cyclicShiftViaLowerTailF₂₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₄g cyclicShiftViaLowerTailF₂₈₄
  rw [viaLowerTailPair₁₇₃_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₅₃₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R S' R' S).symm) ((𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailF₉₀ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₅₃₇` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₅ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S ≫ ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (assocNat (𝟙 R) (𝟙 S') (braid R' S)) ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₃₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₅₃₇_eq_L₉₀₅ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₃₇ R R' S S' = cyclicShiftViaLowerTailL₉₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₃₇ cyclicShiftViaLowerTailL₉₀₅ cyclicShiftViaLowerTailSeg₅₃₆ cyclicShiftViaLowerTailSeg₅₃₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₂₈₄` with `Seg₅₃₇` cut into segments. -/
def cyclicShiftViaLowerTailL₉₀₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (cyclicShiftViaLowerTailPair₁₇₃x R R' S S') ≪⊗≫
    cyclicShiftViaLowerTailL₉₀₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₈₄_eq_L₉₀₆ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₈₄ R R' S S' = cyclicShiftViaLowerTailL₉₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₈₄ cyclicShiftViaLowerTailL₉₀₆
  rw [viaLowerTailSeg₅₃₇_eq_L₉₀₅]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₈₂ (R R' S S' : B) := ((assocNat (𝟙 R) (𝟙 S') (braid R' S)).symm) ≪≫ (assocNat (𝟙 R) (𝟙 S') (braid R' S))

theorem viaLowerTailPairC₈₂_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₈₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction, after the mate readings, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₈₅g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) (cyclicShiftViaLowerTailPair₁₇₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (cyclicShiftViaLowerTailPairC₈₂ R R' S S') ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₃₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₉₀₆_eq_F₂₈₅g (R R' S S' : B) : cyclicShiftViaLowerTailL₉₀₆ R R' S S' = cyclicShiftViaLowerTailF₂₈₅g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₉₀₆ cyclicShiftViaLowerTailF₂₈₅g cyclicShiftViaLowerTailPair₁₇₃x cyclicShiftViaLowerTailL₉₀₅ cyclicShiftViaLowerTailPairC₈₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction, after the mate readings, reduction step 12. -/
def cyclicShiftViaLowerTailF₂₈₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₄₇₃ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) (cyclicShiftViaLowerTailPair₁₇₃Y R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (Iso.refl (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)))) ((𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₅₃₉ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
