import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailcyc

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 78

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 5: slide (whiskerLeftEquivCounit R' (assocCounit R S' S)).symm before, then cancel; cancel whiskerLeftEquivUnit R' (assocUnit R S' S) with step 74 (right, 1 runs)

Continued in Tailczb.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem viaLowerTailF₁₂₄g_eq_F₁₂₄ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₂₄g R R' S S' = cyclicShiftViaLowerTailF₁₂₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₂₄g cyclicShiftViaLowerTailF₁₂₄
  rw [show λ_ ((𝟙 R' ⊗ₘ assoc R S' S)) ≪≫ (ρ_ ((𝟙 R' ⊗ₘ assoc R S' S))).symm ≪≫ whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S)) ((whiskerLeftEquivCounit R' (assocCounit R S' S)).symm) ≪≫ (α_ ((𝟙 R' ⊗ₘ assoc R S' S)) ((𝟙 R' ⊗ₘ assocInv R S' S)) ((𝟙 R' ⊗ₘ assoc R S' S))).symm = whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S' S)) ((𝟙 R' ⊗ₘ assoc R S' S)) from (whiskerRightIso_unit_eq_of_triangle (whiskerLeftEquivUnit R' (assocUnit R S' S)) (whiskerLeftEquivCounit R' (assocCounit R S' S)) (whiskerLeftEquiv_assocUnit_assocCounit_left R' R S' S)).symm]

theorem viaLowerTailF₁₂₃_eq_F₁₂₄_d (R R' S S' : B) : cyclicShiftViaLowerTailF₁₂₃ R R' S S' = cyclicShiftViaLowerTailF₁₂₄ R R' S S' := by
  rw [viaLowerTailF₁₂₃_eq_F₁₂₄g, viaLowerTailF₁₂₄g_eq_F₁₂₄]

/-- `D₂₅₅` with `F₁₂₃` replaced by `F₁₂₄`. -/
def cyclicShiftViaLowerTailD₂₅₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailF₁₂₄ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₂₄₀ R R' S S') ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₂₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₂₅₅_eq_D₂₅₆ (R R' S S' : B) : cyclicShiftViaLowerTailD₂₅₅ R R' S S' = cyclicShiftViaLowerTailD₂₅₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₂₅₅ cyclicShiftViaLowerTailD₂₅₆
  rw [viaLowerTailF₁₂₃_eq_F₁₂₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₄₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₄₅ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((pentagonator R' R S' S).symm) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₂₅₀ (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S' S)) ((𝟙 R' ⊗ₘ assoc R S' S))) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S)) (whiskerRightIso ((assocCounit R' (R ⊗ S') S).symm) ((𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S') S).symm) (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R' R S' S) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso ((𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S) (cyclicShiftViaLowerTailSeg₂₃₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- `F₁₂₄` cut into segments. -/
def cyclicShiftViaLowerTailL₃₇₇ (R R' S S' : B) :
    assocInv (S' ⊗ R) R' S ≫ ((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₄₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R' R S' ⊗ₘ 𝟙 S) ≫ assoc R' (R ⊗ S') S) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₅₀ R R' S S') ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailSeg₂₄₈ R R' S S') ((𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₁₂₄_eq_L₃₇₇ (R R' S S' : B) : cyclicShiftViaLowerTailF₁₂₄ R R' S S' = cyclicShiftViaLowerTailL₃₇₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₁₂₄ cyclicShiftViaLowerTailL₃₇₇ cyclicShiftViaLowerTailSeg₂₄₉ cyclicShiftViaLowerTailSeg₂₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerTailPair₇₅Y (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≅
      assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit R' (R ⊗ S') S).symm) ((𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit R' R S') S).symm) (assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso (pentagonator R' R S' S) (assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) (whiskerRightIso ((compUnit₂ (assocUnit (R' ⊗ R) S' S) (assocUnit R' R (S' ⊗ S))).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)) ≪⊗≫
    whiskerLeftIso (assocInv R' (R ⊗ S') S) (cyclicShiftViaLowerTailSeg₂₃₃ R R' S S') ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₇₅ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S' S)) _ ≪≫ whiskerLeftIso _ (cyclicShiftViaLowerTailPair₇₅Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₇₅x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftViaLowerTailPair₇₅Y R R' S S') ≪≫ whiskerRightIso (whiskerLeftEquivUnit R' (assocUnit R S' S)) _

theorem viaLowerTailPair₇₅_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₇₅ R R' S S' = cyclicShiftViaLowerTailPair₇₅x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After BRK-K along `S' ⊗ −`, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₁₂₅g (R R' S S' : B) :
    (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫ assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 R' ⊗ₘ assoc R S' S) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ ((𝟙 R' ⊗ₘ braid R S') ⊗ₘ 𝟙 S) ≫ (assocInv R' S' R ⊗ₘ 𝟙 S) ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ assoc S' (R' ⊗ R) S ≫ (𝟙 S' ⊗ₘ (braid R' R ⊗ₘ 𝟙 S)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerTailPair₇₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailSeg₂₅₀_eq_F₁₂₅g (R R' S S' : B) : cyclicShiftViaLowerTailSeg₂₅₀ R R' S S' = cyclicShiftViaLowerTailF₁₂₅g R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₂₅₀ cyclicShiftViaLowerTailF₁₂₅g cyclicShiftViaLowerTailPair₇₅ cyclicShiftViaLowerTailPair₇₅Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
