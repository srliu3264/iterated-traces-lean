import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailbf

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 33

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 11: cancel (assocCounit S' (S ⊗ R') R).symm with step 123 (right, 1 runs)
* reduction step 12: cancel tensorIdLeft R R' (braid S' S) with step 27 (right, 2 runs)

Continued in Tailbh.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `D₄₉` with `D₄₈` replaced by `F₃₃`. -/
def cyclicShiftViaLowerTailD₅₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₇₅ R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftViaLowerTailF₃₃ R R' S S') ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 (S' ⊗ S) ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₇₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₄₉_eq_D₅₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₄₉ R R' S S' = cyclicShiftViaLowerTailD₅₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₄₉ cyclicShiftViaLowerTailD₅₁
  rw [viaLowerTailD₄₈_eq_F₃₃_d]

/-- `D₅₀` with `D₄₉` replaced by `D₅₁`. -/
def cyclicShiftViaLowerTailD₅₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₂ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailSeg₆₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₅₁ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (Iso.refl ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₇₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₅₀_eq_D₅₂ (R R' S S' : B) : cyclicShiftViaLowerTailD₅₀ R R' S S' = cyclicShiftViaLowerTailD₅₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₅₀ cyclicShiftViaLowerTailD₅₂
  rw [viaLowerTailD₄₉_eq_D₅₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₈₃ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S) (cyclicShiftPentR0 S S' R' R) ≪⊗≫
    whiskerRightIso ((assocUnit R (R' ⊗ S') S).symm) ((assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S) ≪⊗≫
    Iso.refl _

/-- `M₄` cut into segments. -/
def cyclicShiftViaLowerTailL₁₃₅ (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerLeftIso (assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S)) (tensorIdLeft R R' (braid S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₈₃ R R' S S') ((𝟙 (R ⊗ R') ⊗ₘ braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailM₄_eq_L₁₃₅ (R R' S S' : B) : cyclicShiftViaLowerTailM₄ R R' S S' = cyclicShiftViaLowerTailL₁₃₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailM₄ cyclicShiftViaLowerTailL₁₃₅ cyclicShiftViaLowerTailSeg₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₃₇` with `M₄` cut into segments. -/
def cyclicShiftViaLowerTailL₁₃₆ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailL₁₃₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₆ R R' S S') ((𝟙 (R ⊗ R') ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₃₇_eq_L₁₃₆ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₇ R R' S S' = cyclicShiftViaLowerTailL₁₃₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₇ cyclicShiftViaLowerTailL₁₃₆
  rw [viaLowerTailM₄_eq_L₁₃₅]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerTailPair₂₃Y (R R' S S' : B) :
    assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ assocInv R R' (S' ⊗ S) ≅
      (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₈₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv R R' S' ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailSeg₃₆ R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₂₃ (R R' S S' : B) := whiskerLeftIso _ (tensorIdLeft R R' (braid S' S)) ≪≫ whiskerRightIso (cyclicShiftViaLowerTailPair₂₃Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₂₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerTailPair₂₃Y R R' S S') _ ≪≫ whiskerLeftIso _ (tensorIdLeft R R' (braid S' S))

theorem viaLowerTailPair₂₃_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₂₃ R R' S S' = cyclicShiftViaLowerTailPair₂₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The tail path against the mirror reduction, first reduction, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₃₄g (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailPair₂₃ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₁₃₆_eq_F₃₄g (R R' S S' : B) : cyclicShiftViaLowerTailL₁₃₆ R R' S S' = cyclicShiftViaLowerTailF₃₄g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₁₃₆ cyclicShiftViaLowerTailF₃₄g cyclicShiftViaLowerTailL₁₃₅ cyclicShiftViaLowerTailPair₂₃ cyclicShiftViaLowerTailPair₂₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The tail path against the mirror reduction, first reduction, reduction step 12. -/
def cyclicShiftViaLowerTailF₃₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (cyclicShiftViaLowerTailPair₂₃x R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₃₄g_eq_F₃₄ (R R' S S' : B) : cyclicShiftViaLowerTailF₃₄g R R' S S' = cyclicShiftViaLowerTailF₃₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₃₄g cyclicShiftViaLowerTailF₃₄
  rw [viaLowerTailPair₂₃_eq]

theorem viaLowerTailSeg₃₇_eq_F₃₄_d (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₇ R R' S S' = cyclicShiftViaLowerTailF₃₄ R R' S S' := by
  rw [viaLowerTailSeg₃₇_eq_L₁₃₆, viaLowerTailL₁₃₆_eq_F₃₄g, viaLowerTailF₃₄g_eq_F₃₄]

/-- `Seg₆₀` with `Seg₃₇` replaced by `F₃₄`. -/
def cyclicShiftViaLowerTailD₅₃ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailF₃₄ R R' S S') (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftViaLowerTailSeg₅₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₆₀_eq_D₅₃ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₆₀ R R' S S' = cyclicShiftViaLowerTailD₅₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₆₀ cyclicShiftViaLowerTailD₅₃
  rw [viaLowerTailSeg₃₇_eq_F₃₄_d]

/-- `D₅₂` with `Seg₆₀` replaced by `D₅₃`. -/
def cyclicShiftViaLowerTailD₅₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₃₂ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailD₅₃ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₅₁ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (Iso.refl ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₇₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₅₂_eq_D₅₄ (R R' S S' : B) : cyclicShiftViaLowerTailD₅₂ R R' S S' = cyclicShiftViaLowerTailD₅₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₅₂ cyclicShiftViaLowerTailD₅₄
  rw [viaLowerTailSeg₆₀_eq_D₅₃]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₈₄ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ ((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailM₃ R R' S S') ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S)) (assocInvNat (𝟙 R) (𝟙 R') (braid S' S)) ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₂₃Y R R' S S') (((𝟙 R ⊗ₘ 𝟙 R') ⊗ₘ braid S' S))) ≪⊗≫
    Iso.refl _

/-- `F₃₄` cut into segments. -/
def cyclicShiftViaLowerTailL₁₃₇ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₈₄ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (tensorIdLeft R R' (braid S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₃₄_eq_L₁₃₇ (R R' S S' : B) : cyclicShiftViaLowerTailF₃₄ R R' S S' = cyclicShiftViaLowerTailL₁₃₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₃₄ cyclicShiftViaLowerTailL₁₃₇ cyclicShiftViaLowerTailPair₂₃x cyclicShiftViaLowerTailSeg₈₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₅₃` with `F₃₄` cut into segments. -/
def cyclicShiftViaLowerTailL₁₃₈ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₁₃₇ R R' S S') (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftViaLowerTailSeg₅₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₅₃_eq_L₁₃₈ (R R' S S' : B) : cyclicShiftViaLowerTailD₅₃ R R' S S' = cyclicShiftViaLowerTailL₁₃₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₅₃ cyclicShiftViaLowerTailL₁₃₈
  rw [viaLowerTailF₃₄_eq_L₁₃₇]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₈₅ (R R' S S' : B) :
    assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≅
      (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) ((assocUnit S (S' ⊗ R) R').symm) ≪⊗≫
    whiskerLeftIso (assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S'))) (whiskerRightIso ((pentRev R S S' R').symm) (((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerRightIso (assocCounit R (R' ⊗ S) S') ((𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₈₆ (R R' S S' : B) :
    (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorIdLeft R R' (braid S' S)).symm) (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerRightIso (assocNat (𝟙 R) (𝟙 R') (braid S' S)) ((𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S)) (whiskerRightIso ((whiskerLeftEquivCounit R (assocCounit R' S' S)).symm) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S)) (whiskerRightIso ((assocCounit R (R' ⊗ S') S).symm) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ (𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (tensorLeftIso₆₆ R (breenFramedIsoMirrorR R' S' S)) ((𝟙 R ⊗ₘ assocInv S S' R') ≫ assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ (𝟙 R ⊗ₘ (braid S' S ⊗ₘ 𝟙 R'))) (whiskerRightIso ((whiskerLeftEquivUnit R (assocUnit S S' R')).symm) (assocInv R (S ⊗ S') R' ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso (assocInvNat (𝟙 R) (braid S' S) (𝟙 R')) ((assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ (𝟙 R ⊗ₘ assocInv S' S R')) (whiskerRightIso ((pentVar₄ R S' S R').symm) (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S))) (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')) (assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R S' S) R') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S S' R) R').symm) (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (assocNat (braid S' S) (𝟙 R) (𝟙 R')) ≪⊗≫
    Iso.refl _

/-- `Seg₅₉` cut into segments. -/
def cyclicShiftViaLowerTailL₁₃₉ (R R' S S' : B) :
    (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (whiskerRightIso (cyclicShiftViaLowerTailSeg₈₅ R R' S S') ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailSeg₈₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₅₉_eq_L₁₃₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₅₉ R R' S S' = cyclicShiftViaLowerTailL₁₃₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₅₉ cyclicShiftViaLowerTailL₁₃₉ cyclicShiftViaLowerTailSeg₈₅ cyclicShiftViaLowerTailSeg₈₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₅₃` with `Seg₅₉` cut into segments. -/
def cyclicShiftViaLowerTailL₁₄₀ (R R' S S' : B) :
    (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv R' S' S) ≫ assocInv R (R' ⊗ S') S ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid R' S)) ≫ assocInv R S' (S ⊗ R') ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₁₃₇ R R' S S') (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso (assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (cyclicShiftViaLowerTailL₁₃₉ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerTailL₁₃₈_eq_L₁₄₀ (R R' S S' : B) : cyclicShiftViaLowerTailL₁₃₈ R R' S S' = cyclicShiftViaLowerTailL₁₄₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₁₃₈ cyclicShiftViaLowerTailL₁₄₀
  rw [viaLowerTailSeg₅₉_eq_L₁₃₉]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₂₄ (R R' S S' : B) := whiskerRightIso (tensorIdLeft R R' (braid S' S)) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (cyclicShiftViaLowerTailSeg₈₅ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₂₄x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S')) (cyclicShiftViaLowerTailSeg₈₅ R R' S S')) ≪≫ whiskerRightIso (tensorIdLeft R R' (braid S' S)) _

theorem viaLowerTailPair₂₄_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₂₄ R R' S S' = cyclicShiftViaLowerTailPair₂₄x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

end BraidedMonoidalBicategory
end Cattrace
