import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailam

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 14

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 1: cancel assocNat (𝟙 R) (𝟙 S') (braid S R') with step 119 (right, 1 runs)

Continued in Tailao.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailD₅_eq_L₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₅ R R' S S' = cyclicShiftViaLowerTailL₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₅ cyclicShiftViaLowerTailL₁ cyclicShiftViaLowerTailSeg₁ cyclicShiftViaLowerTailSeg₂ cyclicShiftViaLowerTailSeg₃ cyclicShiftViaLowerTailSeg₄ cyclicShiftViaLowerTailSeg₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₆ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ ((𝟙 R ⊗ₘ 𝟙 S') ⊗ₘ braid S R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) ((whiskerLeftEquivCounit (R ⊗ S') (syllepsis R' S)).symm) ≪⊗≫
    whiskerRightIso (blockUnitMerge (braid S' R) (braid R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid S R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) ((tensorIdLeft R S' (braid S R')).symm) ≪⊗≫
    Iso.refl _

/-- `M₂` cut into segments. -/
def cyclicShiftViaLowerTailL₂ (R R' S S' : B) :
    (braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assoc R S' (R' ⊗ S) ≅
      (braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₆ R R' S S') (assoc R S' (R' ⊗ S)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (assocNat (𝟙 R) (𝟙 S') (braid S R')) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
