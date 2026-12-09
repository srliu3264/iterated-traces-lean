import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Taildg

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 86

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 2: slide whiskerRightEquivCounit (assocCounit S' R R') S before, then cancel; cancel (pentagonator S' R R' S).symm with step 80 (right, 1 runs)

Continued in Taildi.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₄₁_eq_F₁₄₂g (R R' S S' : B) : cyclicShiftViaLowerTailL₄₄₁ R R' S S' = cyclicShiftViaLowerTailF₁₄₂g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₄₁ cyclicShiftViaLowerTailF₁₄₂g cyclicShiftViaLowerTailL₄₃₀ cyclicShiftViaLowerTailL₄₄₀ cyclicShiftViaLowerTailPair₈₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 2. -/
def cyclicShiftViaLowerTailF₁₄₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₁ R R' S S') (assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₈₅x R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₈₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₄₂g_eq_F₁₄₂ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₄₂g R R' S S' = cyclicShiftViaLowerTailF₁₄₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₄₂g cyclicShiftViaLowerTailF₁₄₂
  rw [viaLowerTailPair₈₅_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₈₇ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≅
      (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₅ R R' S S' ≪⊗≫
    whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S) ≪⊗≫
    Iso.refl _

/-- `Seg₂₁₁` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₂ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≅
      (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc S' R (R' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₇ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailSeg₂₀₉ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₂₁₁_eq_L₄₄₂ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₁₁ R R' S S' = cyclicShiftViaLowerTailL₄₄₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₁₁ cyclicShiftViaLowerTailL₄₄₂ cyclicShiftViaLowerTailSeg₂₈₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₂₈₃` with `Seg₂₁₁` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₃ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' R') S) (assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₄₄₂ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₁₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₂₈₃_eq_L₄₄₃ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₃ R R' S S' = cyclicShiftViaLowerTailL₄₄₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₈₃ cyclicShiftViaLowerTailL₄₄₃
  rw [viaLowerTailSeg₂₁₁_eq_L₄₄₂]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₈₈ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≅
      (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit R S' R') S) (assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₈₇ R R' S S' ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₈₉ (R R' S S' : B) :
    (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₀₉ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₁₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₂₈₃` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₄ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₈ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₈₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₄₃_eq_L₄₄₄ (R R' S S' : B) : cyclicShiftViaLowerTailL₄₄₃ R R' S S' = cyclicShiftViaLowerTailL₄₄₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₄₃ cyclicShiftViaLowerTailL₄₄₄ cyclicShiftViaLowerTailL₄₄₂ cyclicShiftViaLowerTailSeg₂₈₈ cyclicShiftViaLowerTailSeg₂₈₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₂₈₃_eq_L₄₄₄_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₃ R R' S S' = cyclicShiftViaLowerTailL₄₄₄ R R' S S' := by
  rw [viaLowerTailSeg₂₈₃_eq_L₄₄₃, viaLowerTailL₄₄₃_eq_L₄₄₄]

/-- `Seg₂₈₄` with `Seg₂₈₃` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₅ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailL₄₄₄ R R' S S') ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₂₈₄_eq_L₄₄₅ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₄ R R' S S' = cyclicShiftViaLowerTailL₄₄₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₈₄ cyclicShiftViaLowerTailL₄₄₅
  rw [viaLowerTailSeg₂₈₃_eq_L₄₄₄_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₉₀ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailSeg₂₈₉ R R' S S') ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Seg₂₈₄` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₆ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₈ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₄₅_eq_L₄₄₆ (R R' S S' : B) : cyclicShiftViaLowerTailL₄₄₅ R R' S S' = cyclicShiftViaLowerTailL₄₄₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₄₅ cyclicShiftViaLowerTailL₄₄₆ cyclicShiftViaLowerTailL₄₄₄ cyclicShiftViaLowerTailSeg₂₉₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₂₈₄_eq_L₄₄₆_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₄ R R' S S' = cyclicShiftViaLowerTailL₄₄₆ R R' S S' := by
  rw [viaLowerTailSeg₂₈₄_eq_L₄₄₅, viaLowerTailL₄₄₅_eq_L₄₄₆]

/-- `Seg₂₈₅` with `Seg₂₈₄` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₇ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailL₄₄₆ R R' S S' ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₂₈₅_eq_L₄₄₇ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₅ R R' S S' = cyclicShiftViaLowerTailL₄₄₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₈₅ cyclicShiftViaLowerTailL₄₄₇
  rw [viaLowerTailSeg₂₈₄_eq_L₄₄₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₉₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₀ R R' S S' ≪⊗≫
    whiskerRightIso ((unitBlockMerge (braid S' R) (braid R' S)).symm) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Seg₂₈₅` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₈ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₈ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₄₇_eq_L₄₄₈ (R R' S S' : B) : cyclicShiftViaLowerTailL₄₄₇ R R' S S' = cyclicShiftViaLowerTailL₄₄₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₄₇ cyclicShiftViaLowerTailL₄₄₈ cyclicShiftViaLowerTailL₄₄₆ cyclicShiftViaLowerTailSeg₂₉₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₂₈₅_eq_L₄₄₈_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₅ R R' S S' = cyclicShiftViaLowerTailL₄₄₈ R R' S S' := by
  rw [viaLowerTailSeg₂₈₅_eq_L₄₄₇, viaLowerTailL₄₄₇_eq_L₄₄₈]

/-- `Seg₂₈₆` with `Seg₂₈₅` cut into segments. -/
def cyclicShiftViaLowerTailL₄₄₉ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₄₄₈ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₂₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₂₈₆_eq_L₄₄₉ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₆ R R' S S' = cyclicShiftViaLowerTailL₄₄₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₈₆ cyclicShiftViaLowerTailL₄₄₉
  rw [viaLowerTailSeg₂₈₅_eq_L₄₄₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₉₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₉₁ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₂₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₂₈₆` cut into segments. -/
def cyclicShiftViaLowerTailL₄₅₀ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ assocInv (R ⊗ S') R' S ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≅
      assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₈ R R' S S') ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₄₉_eq_L₄₅₀ (R R' S S' : B) : cyclicShiftViaLowerTailL₄₄₉ R R' S S' = cyclicShiftViaLowerTailL₄₅₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₄₉ cyclicShiftViaLowerTailL₄₅₀ cyclicShiftViaLowerTailL₄₄₈ cyclicShiftViaLowerTailSeg₂₉₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailSeg₂₈₆_eq_L₄₅₀_cut (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₆ R R' S S' = cyclicShiftViaLowerTailL₄₅₀ R R' S S' := by
  rw [viaLowerTailSeg₂₈₆_eq_L₄₄₉, viaLowerTailL₄₄₉_eq_L₄₅₀]

/-- `F₁₄₂` with `Seg₂₈₆` cut into segments. -/
def cyclicShiftViaLowerTailL₄₅₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₁ R R' S S') (assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailPair₈₅x R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailL₄₅₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₄₂_eq_L₄₅₁ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₄₂ R R' S S' = cyclicShiftViaLowerTailL₄₅₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₄₂ cyclicShiftViaLowerTailL₄₅₁
  rw [viaLowerTailSeg₂₈₆_eq_L₄₅₀_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₈₆ (R R' S S' : B) := whiskerLeftIso _ ((pentagonator S' R R' S).symm) ≪≫ whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₈ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₈₆x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₈ R R' S S') _ ≪≫ whiskerLeftIso _ ((pentagonator S' R R' S).symm)

theorem viaLowerTailPair₈₆_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₈₆ R R' S S' = cyclicShiftViaLowerTailPair₈₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₄₃g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₁ R R' S S') (assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₂ R R' S S') (((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailPair₈₆ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₄₅₁_eq_F₁₄₃g (R R' S S' : B) : cyclicShiftViaLowerTailL₄₅₁ R R' S S' = cyclicShiftViaLowerTailF₁₄₃g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₄₅₁ cyclicShiftViaLowerTailF₁₄₃g cyclicShiftViaLowerTailPair₈₅x cyclicShiftViaLowerTailL₄₅₀ cyclicShiftViaLowerTailPair₈₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S', ν_{R,R'}, S)`, reduction step 2. -/
def cyclicShiftViaLowerTailF₁₄₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₁ R R' S S') (assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₈₂ R R' S S') (((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailPair₈₆x R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₁₄₃g_eq_F₁₄₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₄₃g R R' S S' = cyclicShiftViaLowerTailF₁₄₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₄₃g cyclicShiftViaLowerTailF₁₄₃
  rw [viaLowerTailPair₈₆_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₉₃ (R R' S S' : B) :
    (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₁₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₂₈₉` cut into segments. -/
def cyclicShiftViaLowerTailL₄₅₂ (R R' S S' : B) :
    (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso (pentagonator S' R R' S) ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₃ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₂₈₉_eq_L₄₅₂ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₈₉ R R' S S' = cyclicShiftViaLowerTailL₄₅₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₈₉ cyclicShiftViaLowerTailL₄₅₂ cyclicShiftViaLowerTailSeg₂₀₉ cyclicShiftViaLowerTailSeg₂₉₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₂₉₀` with `Seg₂₈₉` cut into segments. -/
def cyclicShiftViaLowerTailL₄₅₃ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailL₄₅₂ R R' S S') ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₂₉₀_eq_L₄₅₃ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₉₀ R R' S S' = cyclicShiftViaLowerTailL₄₅₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₉₀ cyclicShiftViaLowerTailL₄₅₃
  rw [viaLowerTailSeg₂₈₉_eq_L₄₅₂]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₉₄ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ assoc (S' ⊗ R) R' S ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (cyclicShiftViaLowerTailSeg₂₉₃ R R' S S') ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Seg₂₉₀` cut into segments. -/
def cyclicShiftViaLowerTailL₄₅₄ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso (pentagonator S' R R' S) ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₉₄ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
