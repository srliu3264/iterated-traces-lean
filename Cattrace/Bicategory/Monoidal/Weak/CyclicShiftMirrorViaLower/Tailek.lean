import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailej

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 115

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* reduction step 8: cancel assocCounit (R ⊗ S') R' S with step 49 (right, 1 runs)
* SL-R inverted, backwards (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`, Region6fT20g): π's un-kill `ν_{R,R'}⁻¹` in the slot `− ⊗ (S' ⊗ S)` with the passages of `b_{R,R'}` (π's step 5) and `b_{R',R}` (N2's slide path, read as the mate of `a`'s naturality) through `a_{·,S',S}` is the nested un-kill in the slot `(− ⊗ S') ⊗ S`; it cancels the kill (R8 of the proof)
* reduction step 1: slide (assocCounit (R' ⊗ R) S' S).symm before, then cancel; cancel assocUnit (R' ⊗ R) S' S with step 43 (right, 1 runs)
* reduction step 2: exchange blocks [35,39) and [39,41) (L) to enable a cancellation

Continued in Tailel.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₇₀₀_eq_F₂₁₀g (R R' S S' : B) : cyclicShiftViaLowerTailL₇₀₀ R R' S S' = cyclicShiftViaLowerTailF₂₁₀g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₇₀₀ cyclicShiftViaLowerTailF₂₁₀g cyclicShiftViaLowerTailPair₁₃₁x cyclicShiftViaLowerTailL₆₉₉ cyclicShiftViaLowerTailPairC₅₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After BRK-K along `− ⊗ S`, reduction step 8. -/
def cyclicShiftViaLowerTailF₂₁₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (cyclicShiftViaLowerTailPair₁₃₁Y R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (Iso.refl (assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₁₀g_eq_F₂₁₀ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₀g R R' S S' = cyclicShiftViaLowerTailF₂₁₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₀g cyclicShiftViaLowerTailF₂₁₀
  rw [viaLowerTailPairC₅₈_eq]

/-- `a•`'s naturality cell `assocInvNat (braid R' R) (𝟙 S') (𝟙 S)` read as the vertical mate of `a`'s. -/
def cyclicShiftViaLowerTailN₆ (R R' S S' : B) :
    (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S) ≪⊗≫
    (vmate (assocCounit (R' ⊗ R) S' S) (assocUnit (R ⊗ R') S' S) (assocNat (braid R' R) (𝟙 S') (𝟙 S)).symm).symm ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₃₆₇_eq_N₆ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₆₇ R R' S S' = cyclicShiftViaLowerTailN₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₆₇ cyclicShiftViaLowerTailN₆
  rw [show assocInvNat (braid R' R) (𝟙 S') (𝟙 S) = (vmate (assocCounit (R' ⊗ R) S' S) (assocUnit (R ⊗ R') S' S) (assocNat (braid R' R) (𝟙 S') (𝟙 S)).symm).symm from by rw [← assocInvNat_symm_eq_vmate_weak, Iso.symm_symm_eq]]

/-- `Seg₃₉₂` with `Seg₃₆₇` replaced by `N₆`. -/
def cyclicShiftViaLowerTailD₃₅₁ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailN₆ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₃₉₂_eq_D₃₅₁ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₃₉₂ R R' S S' = cyclicShiftViaLowerTailD₃₅₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₃₉₂ cyclicShiftViaLowerTailD₃₅₁
  rw [viaLowerTailSeg₃₆₇_eq_N₆]

/-- `Pair₁₂₂Y` with `Seg₃₉₂` replaced by `D₃₅₁`. -/
def cyclicShiftViaLowerTailD₃₅₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailD₃₅₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₃ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S ≪⊗≫
    Iso.refl _

theorem viaLowerTailPair₁₂₂Y_eq_D₃₅₂ (R R' S S' : B) : cyclicShiftViaLowerTailPair₁₂₂Y R R' S S' = cyclicShiftViaLowerTailD₃₅₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailPair₁₂₂Y cyclicShiftViaLowerTailD₃₅₂
  rw [viaLowerTailSeg₃₉₂_eq_D₃₅₁]

/-- `Seg₄₁₅` with `Pair₁₂₂Y` replaced by `D₃₅₂`. -/
def cyclicShiftViaLowerTailD₃₅₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≅
      assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₅₂ R R' S S') (assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₄₁₅_eq_D₃₅₃ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₄₁₅ R R' S S' = cyclicShiftViaLowerTailD₃₅₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₄₁₅ cyclicShiftViaLowerTailD₃₅₃
  rw [viaLowerTailPair₁₂₂Y_eq_D₃₅₂]

/-- `Seg₄₂₃` with `Seg₄₁₅` replaced by `D₃₅₃`. -/
def cyclicShiftViaLowerTailD₃₅₄ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≅
      𝟙 ((R ⊗ S') ⊗ (R' ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₅₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailSeg₄₂₃_eq_D₃₅₄ (R R' S S' : B) : cyclicShiftViaLowerTailSeg₄₂₃ R R' S S' = cyclicShiftViaLowerTailD₃₅₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailSeg₄₂₃ cyclicShiftViaLowerTailD₃₅₄
  rw [viaLowerTailSeg₄₁₅_eq_D₃₅₃]

/-- `Pair₁₃₁Y` with `Seg₄₂₃` replaced by `D₃₅₄`. -/
def cyclicShiftViaLowerTailD₃₅₅ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailSeg₄₂₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₀ R R' S S') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₅₄ R R' S S') ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailPair₁₃₁Y_eq_D₃₅₅ (R R' S S' : B) : cyclicShiftViaLowerTailPair₁₃₁Y R R' S S' = cyclicShiftViaLowerTailD₃₅₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailPair₁₃₁Y cyclicShiftViaLowerTailD₃₅₅
  rw [viaLowerTailSeg₄₂₃_eq_D₃₅₄]

/-- `F₂₁₀` with `Pair₁₃₁Y` replaced by `D₃₅₅`. -/
def cyclicShiftViaLowerTailD₃₅₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₅₅ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (Iso.refl (assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₁₀_eq_D₃₅₆ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₀ R R' S S' = cyclicShiftViaLowerTailD₃₅₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₀ cyclicShiftViaLowerTailD₃₅₆
  rw [viaLowerTailPair₁₃₁Y_eq_D₃₅₅]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₄₂₇ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (braid R' R) (𝟙 S') (𝟙 S)).symm) (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ((assocUnit (R ⊗ R') S' S).symm) ≪⊗≫
    Iso.refl _

/-- `N₆` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₁ (R R' S S' : B) :
    (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerRightIso ((assocCounit (R' ⊗ R) S' S).symm) ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₄₂₇ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailN₆_eq_L₇₀₁ (R R' S S' : B) : cyclicShiftViaLowerTailN₆ R R' S S' = cyclicShiftViaLowerTailL₇₀₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailN₆ cyclicShiftViaLowerTailL₇₀₁ vmate cyclicShiftViaLowerTailSeg₄₂₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₃₅₁` with `N₆` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₂ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (cyclicShiftViaLowerTailL₇₀₁ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₁_eq_L₇₀₂ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₁ R R' S S' = cyclicShiftViaLowerTailL₇₀₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₁ cyclicShiftViaLowerTailL₇₀₂
  rw [viaLowerTailN₆_eq_L₇₀₁]

/-- After `a•`'s naturality at `b_{R',R}` is read as a mate, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₁₁g (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerRightIso (λ_ (assoc (R' ⊗ R) S' S) ≪≫ (ρ_ (assoc (R' ⊗ R) S' S)).symm ≪≫ whiskerLeftIso (assoc (R' ⊗ R) S' S) ((assocCounit (R' ⊗ R) S' S).symm) ≪≫ (α_ (assoc (R' ⊗ R) S' S) (assocInv (R' ⊗ R) S' S) (assoc (R' ⊗ R) S' S)).symm) ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₄₂₇ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₇₀₂_eq_F₂₁₁g (R R' S S' : B) : cyclicShiftViaLowerTailL₇₀₂ R R' S S' = cyclicShiftViaLowerTailF₂₁₁g R R' S S' := by
  unfold cyclicShiftViaLowerTailL₇₀₂ cyclicShiftViaLowerTailF₂₁₁g cyclicShiftViaLowerTailL₇₀₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After `a•`'s naturality at `b_{R',R}` is read as a mate, reduction step 1. -/
def cyclicShiftViaLowerTailF₂₁₁ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit (R' ⊗ R) S' S) (assoc (R' ⊗ R) S' S)) ((braid R' R ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 S)) ≫ assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S ≫ assocInv (R' ⊗ R) S' S) (cyclicShiftViaLowerTailSeg₄₂₇ R R' S S') ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₁₁g_eq_F₂₁₁ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₁g R R' S S' = cyclicShiftViaLowerTailF₂₁₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₁g cyclicShiftViaLowerTailF₂₁₁
  rw [show λ_ (assoc (R' ⊗ R) S' S) ≪≫ (ρ_ (assoc (R' ⊗ R) S' S)).symm ≪≫ whiskerLeftIso (assoc (R' ⊗ R) S' S) ((assocCounit (R' ⊗ R) S' S).symm) ≪≫ (α_ (assoc (R' ⊗ R) S' S) (assocInv (R' ⊗ R) S' S) (assoc (R' ⊗ R) S' S)).symm = whiskerRightIso (assocUnit (R' ⊗ R) S' S) (assoc (R' ⊗ R) S' S) from (whiskerRightIso_unit_eq_of_triangle (assocUnit (R' ⊗ R) S' S) (assocCounit (R' ⊗ R) S' S) (assocUnit_assocCounit_left (R' ⊗ R) S' S)).symm]

theorem viaLowerTailD₃₅₁_eq_F₂₁₁_d (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₁ R R' S S' = cyclicShiftViaLowerTailF₂₁₁ R R' S S' := by
  rw [viaLowerTailD₃₅₁_eq_L₇₀₂, viaLowerTailL₇₀₂_eq_F₂₁₁g, viaLowerTailF₂₁₁g_eq_F₂₁₁]

/-- `D₃₅₂` with `D₃₅₁` replaced by `F₂₁₁`. -/
def cyclicShiftViaLowerTailD₃₅₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailF₂₁₁ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₃ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₂_eq_D₃₅₇ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₂ R R' S S' = cyclicShiftViaLowerTailD₃₅₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₂ cyclicShiftViaLowerTailD₃₅₇
  rw [viaLowerTailD₃₅₁_eq_F₂₁₁_d]

/-- `D₃₅₃` with `D₃₅₂` replaced by `D₃₅₇`. -/
def cyclicShiftViaLowerTailD₃₅₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≅
      assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₅₇ R R' S S') (assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₃_eq_D₃₅₈ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₃ R R' S S' = cyclicShiftViaLowerTailD₃₅₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₃ cyclicShiftViaLowerTailD₃₅₈
  rw [viaLowerTailD₃₅₂_eq_D₃₅₇]

/-- `D₃₅₄` with `D₃₅₃` replaced by `D₃₅₈`. -/
def cyclicShiftViaLowerTailD₃₅₉ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≅
      𝟙 ((R ⊗ S') ⊗ (R' ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₅₈ R R' S S') ((𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₄_eq_D₃₅₉ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₄ R R' S S' = cyclicShiftViaLowerTailD₃₅₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₄ cyclicShiftViaLowerTailD₃₅₉
  rw [viaLowerTailD₃₅₃_eq_D₃₅₈]

/-- `D₃₅₅` with `D₃₅₄` replaced by `D₃₅₉`. -/
def cyclicShiftViaLowerTailD₃₆₀ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailSeg₄₂₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₀ R R' S S') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₅₉ R R' S S') ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₅_eq_D₃₆₀ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₅ R R' S S' = cyclicShiftViaLowerTailD₃₆₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₅ cyclicShiftViaLowerTailD₃₆₀
  rw [viaLowerTailD₃₅₄_eq_D₃₅₉]

/-- `D₃₅₆` with `D₃₅₅` replaced by `D₃₆₀`. -/
def cyclicShiftViaLowerTailD₃₆₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₆₀ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (Iso.refl (assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₆_eq_D₃₆₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₆ R R' S S' = cyclicShiftViaLowerTailD₃₆₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₆ cyclicShiftViaLowerTailD₃₆₁
  rw [viaLowerTailD₃₅₅_eq_D₃₆₀]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerTailPair₁₃₂ (R R' S S' : B) := whiskerRightIso (assocUnit (R' ⊗ R) S' S) _ ≪≫ whiskerLeftIso _ (cyclicShiftViaLowerTailSeg₄₂₇ R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftViaLowerTailPair₁₃₂x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftViaLowerTailSeg₄₂₇ R R' S S') ≪≫ whiskerRightIso (assocUnit (R' ⊗ R) S' S) _

theorem viaLowerTailPair₁₃₂_eq (R R' S S' : B) : cyclicShiftViaLowerTailPair₁₃₂ R R' S S' = cyclicShiftViaLowerTailPair₁₃₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After `a•`'s naturality at `b_{R',R}` is read as a mate, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₁₂g (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    cyclicShiftViaLowerTailPair₁₃₂ R R' S S' ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₂₁₁_eq_F₂₁₂g (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₁ R R' S S' = cyclicShiftViaLowerTailF₂₁₂g R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₁ cyclicShiftViaLowerTailF₂₁₂g cyclicShiftViaLowerTailPair₁₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After `a•`'s naturality at `b_{R',R}` is read as a mate, reduction step 1. -/
def cyclicShiftViaLowerTailF₂₁₂ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    cyclicShiftViaLowerTailPair₁₃₂x R R' S S' ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ R) S' S).symm) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₁₂g_eq_F₂₁₂ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₂g R R' S S' = cyclicShiftViaLowerTailF₂₁₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₂g cyclicShiftViaLowerTailF₂₁₂
  rw [viaLowerTailPair₁₃₂_eq]

theorem viaLowerTailF₂₁₁_eq_F₂₁₂_d (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₁ R R' S S' = cyclicShiftViaLowerTailF₂₁₂ R R' S S' := by
  rw [viaLowerTailF₂₁₁_eq_F₂₁₂g, viaLowerTailF₂₁₂g_eq_F₂₁₂]

/-- `D₃₅₇` with `F₂₁₁` replaced by `F₂₁₂`. -/
def cyclicShiftViaLowerTailD₃₆₂ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailF₂₁₂ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₃ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₇_eq_D₃₆₂ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₇ R R' S S' = cyclicShiftViaLowerTailD₃₆₂ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₇ cyclicShiftViaLowerTailD₃₆₂
  rw [viaLowerTailF₂₁₁_eq_F₂₁₂_d]

/-- `D₃₅₈` with `D₃₅₇` replaced by `D₃₆₂`. -/
def cyclicShiftViaLowerTailD₃₆₃ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≅
      assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₆₂ R R' S S') (assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₈_eq_D₃₆₃ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₈ R R' S S' = cyclicShiftViaLowerTailD₃₆₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₈ cyclicShiftViaLowerTailD₃₆₃
  rw [viaLowerTailD₃₅₇_eq_D₃₆₂]

/-- `D₃₅₉` with `D₃₅₈` replaced by `D₃₆₃`. -/
def cyclicShiftViaLowerTailD₃₆₄ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≅
      𝟙 ((R ⊗ S') ⊗ (R' ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₆₃ R R' S S') ((𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₅₉_eq_D₃₆₄ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₅₉ R R' S S' = cyclicShiftViaLowerTailD₃₆₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₅₉ cyclicShiftViaLowerTailD₃₆₄
  rw [viaLowerTailD₃₅₈_eq_D₃₆₃]

/-- `D₃₆₀` with `D₃₅₉` replaced by `D₃₆₄`. -/
def cyclicShiftViaLowerTailD₃₆₅ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailSeg₄₂₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₀ R R' S S') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₆₄ R R' S S') ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₀_eq_D₃₆₅ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₀ R R' S S' = cyclicShiftViaLowerTailD₃₆₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₀ cyclicShiftViaLowerTailD₃₆₅
  rw [viaLowerTailD₃₅₉_eq_D₃₆₄]

/-- `D₃₆₁` with `D₃₆₀` replaced by `D₃₆₅`. -/
def cyclicShiftViaLowerTailD₃₆₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₆₅ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (Iso.refl (assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₁_eq_D₃₆₆ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₁ R R' S S' = cyclicShiftViaLowerTailD₃₆₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₁ cyclicShiftViaLowerTailD₃₆₆
  rw [viaLowerTailD₃₆₀_eq_D₃₆₅]

/-- An inverse pair. -/
def cyclicShiftViaLowerTailPairC₅₉ (R R' S S' : B) := (assocUnit (R' ⊗ R) S' S) ≪≫ ((assocUnit (R' ⊗ R) S' S).symm)

theorem viaLowerTailPairC₅₉_eq (R R' S S' : B) : cyclicShiftViaLowerTailPairC₅₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After `a•`'s naturality at `b_{R',R}` is read as a mate, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerTailF₂₁₃g (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₇ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailPairC₅₉ R R' S S') (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₂₁₂_eq_F₂₁₃g (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₂ R R' S S' = cyclicShiftViaLowerTailF₂₁₃g R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₂ cyclicShiftViaLowerTailF₂₁₃g cyclicShiftViaLowerTailPair₁₃₂x cyclicShiftViaLowerTailPairC₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After `a•`'s naturality at `b_{R',R}` is read as a mate, reduction step 1. -/
def cyclicShiftViaLowerTailF₂₁₃ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) (whiskerRightIso ((tensorIdRight (braid R' R) S' S).symm) (assocInv (R ⊗ R') S' S)) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₇ R R' S S' ≪⊗≫
    whiskerRightIso (Iso.refl (𝟙 _)) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ≪⊗≫
    Iso.refl _

theorem viaLowerTailF₂₁₃g_eq_F₂₁₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₃g R R' S S' = cyclicShiftViaLowerTailF₂₁₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₃g cyclicShiftViaLowerTailF₂₁₃
  rw [viaLowerTailPairC₅₉_eq]

theorem viaLowerTailF₂₁₂_eq_F₂₁₃_d (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₂ R R' S S' = cyclicShiftViaLowerTailF₂₁₃ R R' S S' := by
  rw [viaLowerTailF₂₁₂_eq_F₂₁₃g, viaLowerTailF₂₁₃g_eq_F₂₁₃]

/-- `D₃₆₂` with `F₂₁₂` replaced by `F₂₁₃`. -/
def cyclicShiftViaLowerTailD₃₆₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailF₂₁₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₃ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₂_eq_D₃₆₇ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₂ R R' S S' = cyclicShiftViaLowerTailD₃₆₇ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₂ cyclicShiftViaLowerTailD₃₆₇
  rw [viaLowerTailF₂₁₂_eq_F₂₁₃_d]

/-- `D₃₆₃` with `D₃₆₂` replaced by `D₃₆₇`. -/
def cyclicShiftViaLowerTailD₃₆₈ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≅
      assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₆₇ R R' S S') (assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₃_eq_D₃₆₈ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₃ R R' S S' = cyclicShiftViaLowerTailD₃₆₈ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₃ cyclicShiftViaLowerTailD₃₆₈
  rw [viaLowerTailD₃₆₂_eq_D₃₆₇]

/-- `D₃₆₄` with `D₃₆₃` replaced by `D₃₆₈`. -/
def cyclicShiftViaLowerTailD₃₆₉ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≅
      𝟙 ((R ⊗ S') ⊗ (R' ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₆₈ R R' S S') ((𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₂₀₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₄_eq_D₃₆₉ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₄ R R' S S' = cyclicShiftViaLowerTailD₃₆₉ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₄ cyclicShiftViaLowerTailD₃₆₉
  rw [viaLowerTailD₃₆₃_eq_D₃₆₈]

/-- `D₃₆₅` with `D₃₆₄` replaced by `D₃₆₉`. -/
def cyclicShiftViaLowerTailD₃₇₀ (R R' S S' : B) :
    assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≅
      (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S)) (cyclicShiftViaLowerTailSeg₄₂₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc R S' (R' ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S))) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₈₀ R R' S S') ((𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc S' R' S) ≫ assocInv R S' (R' ⊗ S) ≫ (𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailD₃₆₉ R R' S S') ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₅_eq_D₃₇₀ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₅ R R' S S' = cyclicShiftViaLowerTailD₃₇₀ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₅ cyclicShiftViaLowerTailD₃₇₀
  rw [viaLowerTailD₃₆₄_eq_D₃₆₉]

/-- `D₃₆₆` with `D₃₆₅` replaced by `D₃₇₀`. -/
def cyclicShiftViaLowerTailD₃₇₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₁ R R' S S') ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S') ≫ assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S) (whiskerRightIso (cyclicShiftViaLowerTailD₃₇₀ R R' S S') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (R' ⊗ S))) (whiskerRightIso (Iso.refl (assocInv (R ⊗ S') R' S ≫ assoc (R ⊗ S') R' S)) ((𝟙 (R ⊗ S') ⊗ₘ braid R' S) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₆_eq_D₃₇₁ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₆ R R' S S' = cyclicShiftViaLowerTailD₃₇₁ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₆ cyclicShiftViaLowerTailD₃₇₁
  rw [viaLowerTailD₃₆₅_eq_D₃₇₀]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₄₂₈ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S) ((tensorIdRight (braid R' R) S' S).symm) ≪⊗≫
    (assocNat (braid R' R) (𝟙 S') (𝟙 S)).symm ≪⊗≫
    Iso.refl _

/-- `F₂₁₃` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₃ (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≅
      ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₈ R R' S S') (assocInv (R ⊗ R') S' S) ≪⊗≫
    whiskerLeftIso (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) ((assocUnit (R ⊗ R') S' S).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailF₂₁₃_eq_L₇₀₃ (R R' S S' : B) : cyclicShiftViaLowerTailF₂₁₃ R R' S S' = cyclicShiftViaLowerTailL₇₀₃ R R' S S' := by
  unfold cyclicShiftViaLowerTailF₂₁₃ cyclicShiftViaLowerTailL₇₀₃ cyclicShiftViaLowerTailSeg₄₂₇ cyclicShiftViaLowerTailSeg₄₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₃₆₇` with `F₂₁₃` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₄ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailL₇₀₃ R R' S S') ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₃ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₇_eq_L₇₀₄ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₇ R R' S S' = cyclicShiftViaLowerTailL₇₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₇ cyclicShiftViaLowerTailL₇₀₄
  rw [viaLowerTailF₂₁₃_eq_L₇₀₃]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerTailSeg₄₂₉ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R ⊗ R') S' S ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso ((assocUnit (R ⊗ R') S' S).symm) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₃₉₃ R R' S S') (((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S ≪⊗≫
    Iso.refl _

/-- `D₃₆₇` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₅ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≅
      𝟙 ((R ⊗ (S' ⊗ R')) ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₈ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S))) ≪⊗≫
    cyclicShiftViaLowerTailSeg₄₂₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerTailL₇₀₄_eq_L₇₀₅ (R R' S S' : B) : cyclicShiftViaLowerTailL₇₀₄ R R' S S' = cyclicShiftViaLowerTailL₇₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerTailL₇₀₄ cyclicShiftViaLowerTailL₇₀₅ cyclicShiftViaLowerTailL₇₀₃ cyclicShiftViaLowerTailSeg₄₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerTailD₃₆₇_eq_L₇₀₅_cut (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₇ R R' S S' = cyclicShiftViaLowerTailL₇₀₅ R R' S S' := by
  rw [viaLowerTailD₃₆₇_eq_L₇₀₄, viaLowerTailL₇₀₄_eq_L₇₀₅]

/-- `D₃₆₈` with `D₃₆₇` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₆ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≅
      assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailL₇₀₅ R R' S S') (assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

theorem viaLowerTailD₃₆₈_eq_L₇₀₆ (R R' S S' : B) : cyclicShiftViaLowerTailD₃₆₈ R R' S S' = cyclicShiftViaLowerTailL₇₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerTailD₃₆₈ cyclicShiftViaLowerTailL₇₀₆
  rw [viaLowerTailD₃₆₇_eq_L₇₀₅_cut]

/-- `D₃₆₈` cut into segments. -/
def cyclicShiftViaLowerTailL₇₀₇ (R R' S S' : B) :
    ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ (braid R' S' ⊗ₘ 𝟙 S)) ≅
      assoc R (S' ⊗ R') S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≫ (braid R' R ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) ((assocNat (𝟙 R) (braid R' S') (𝟙 S)).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₈ R R' S S') (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S)) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerTailSeg₄₂₉ R R' S S') (assoc R (S' ⊗ R') S) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
