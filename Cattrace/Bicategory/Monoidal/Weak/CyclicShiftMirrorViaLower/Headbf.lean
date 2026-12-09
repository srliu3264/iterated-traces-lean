import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headbe

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 32

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 28: slide (whiskerRightEquivCounit (assocCounit S' R' S) R).symm before, then cancel; cancel whiskerRightEquivUnit (assocUnit S' R' S) R with step 27 (right, 1 runs)

Continued in Headbg.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₇₁_eq_L₂₁₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₇₁ R R' S S' = cyclicShiftViaLowerHeadL₂₁₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₇₁ cyclicShiftViaLowerHeadL₂₁₅ cyclicShiftViaLowerHeadSeg₁₂₇ cyclicShiftViaLowerHeadSeg₁₂₈ cyclicShiftViaLowerHeadSeg₁₂₉ cyclicShiftViaLowerHeadSeg₁₃₀ cyclicShiftViaLowerHeadSeg₁₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₄₂ (R R' S S' : B) := whiskerRightIso (whiskerRightEquivUnit (assocUnit S' R' S) R) _ ≪≫ whiskerLeftIso _ (pentagonator S' R' S R)

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₄₂x (R R' S S' : B) := whiskerLeftIso _ (pentagonator S' R' S R) ≪≫ whiskerRightIso (whiskerRightEquivUnit (assocUnit S' R' S) R) _

theorem viaLowerHeadPair₄₂_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₄₂ R R' S S' = cyclicShiftViaLowerHeadPair₄₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The head path against the mirror reduction, first reduction, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₇₂g (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≅
      (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadPair₄₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₁₂₉_eq_F₇₂g (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₂₉ R R' S S' = cyclicShiftViaLowerHeadF₇₂g R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₂₉ cyclicShiftViaLowerHeadF₇₂g cyclicShiftViaLowerHeadPair₄₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 28. -/
def cyclicShiftViaLowerHeadF₇₂ (R R' S S' : B) :
    (assoc S' R' S ⊗ₘ 𝟙 R) ≫ assoc S' (R' ⊗ S) R ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≅
      (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadPair₄₂x R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₇₂g_eq_F₇₂ (R R' S S' : B) : cyclicShiftViaLowerHeadF₇₂g R R' S S' = cyclicShiftViaLowerHeadF₇₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₇₂g cyclicShiftViaLowerHeadF₇₂
  rw [viaLowerHeadPair₄₂_eq]

theorem viaLowerHeadSeg₁₂₉_eq_F₇₂_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₂₉ R R' S S' = cyclicShiftViaLowerHeadF₇₂ R R' S S' := by
  rw [viaLowerHeadSeg₁₂₉_eq_F₇₂g, viaLowerHeadF₇₂g_eq_F₇₂]

/-- `L₂₁₅` with `Seg₁₂₉` replaced by `F₇₂`. -/
def cyclicShiftViaLowerHeadD₁₇₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ (braid R' S ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₁₂₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₂₈ R R' S S') ((assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso (cyclicShiftViaLowerHeadF₇₂ R R' S S') ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₀ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₁ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadL₂₁₅_eq_D₁₇₀ (R R' S S' : B) : cyclicShiftViaLowerHeadL₂₁₅ R R' S S' = cyclicShiftViaLowerHeadD₁₇₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₂₁₅ cyclicShiftViaLowerHeadD₁₇₀
  rw [viaLowerHeadSeg₁₂₉_eq_F₇₂_d]

theorem viaLowerHeadF₇₁_eq_D₁₇₀_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₇₁ R R' S S' = cyclicShiftViaLowerHeadD₁₇₀ R R' S S' := by
  rw [viaLowerHeadF₇₁_eq_L₂₁₅, viaLowerHeadL₂₁₅_eq_D₁₇₀]

/-- `D₁₆₈` with `F₇₁` replaced by `D₁₇₀`. -/
def cyclicShiftViaLowerHeadD₁₇₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R) (cyclicShiftViaLowerHeadD₁₆₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₁₇₀ R R' S S') ((𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₆₈_eq_D₁₇₁ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₆₈ R R' S S' = cyclicShiftViaLowerHeadD₁₇₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₆₈ cyclicShiftViaLowerHeadD₁₇₁
  rw [viaLowerHeadF₇₁_eq_D₁₇₀_d]

/-- `D₁₆₉` with `D₁₆₈` replaced by `D₁₇₁`. -/
def cyclicShiftViaLowerHeadD₁₇₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₁₇₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadD₁₄₅ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₁₅₁ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₆₉_eq_D₁₇₂ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₆₉ R R' S S' = cyclicShiftViaLowerHeadD₁₇₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₆₉ cyclicShiftViaLowerHeadD₁₇₂
  rw [viaLowerHeadD₁₆₈_eq_D₁₇₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₃₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≅
      (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R)) (whiskerRightIso (compCounit₂ (assocCounit (S' ⊗ R') S R) (assocCounit S' R' (S ⊗ R))) ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R' S R)).symm) (assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R)) ((assocInvNat (𝟙 S') (braid R' S) (𝟙 R)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R))) (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit S R' R)) (assocInv S' (S ⊗ R') R)) ≪⊗≫
    whiskerRightIso ((tensorLeftIso₆₆ S' (breenFramedIsoMirrorR R R' S)).symm) ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `Seg₁₃₀` cut into segments. -/
def cyclicShiftViaLowerHeadL₂₁₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ (assocInv S' R' S ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≅
      (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit S' R' S) R).symm) (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₃₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₁₃₀_eq_L₂₁₆ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₃₀ R R' S S' = cyclicShiftViaLowerHeadL₂₁₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₃₀ cyclicShiftViaLowerHeadL₂₁₆ compCounit₂ cyclicShiftViaLowerHeadSeg₁₃₂ compCounit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₁₇₀` with `Seg₁₃₀` cut into segments. -/
def cyclicShiftViaLowerHeadL₂₁₇ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ (braid R' S ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₁₂₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₂₈ R R' S S') ((assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso (cyclicShiftViaLowerHeadF₇₂ R R' S S') ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadL₂₁₆ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₁ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₇₀_eq_L₂₁₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₇₀ R R' S S' = cyclicShiftViaLowerHeadL₂₁₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₇₀ cyclicShiftViaLowerHeadL₂₁₇
  rw [viaLowerHeadSeg₁₃₀_eq_L₂₁₆]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₂₈ (R R' S S' : B) := (whiskerRightEquivUnit (assocUnit S' R' S) R) ≪≫ ((whiskerRightEquivUnit (assocUnit S' R' S) R).symm)

theorem viaLowerHeadPairC₂₈_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₂₈ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The head path against the mirror reduction, first reduction, reduction step 28 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₇₃g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ (braid R' S ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R)) ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₁₂₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₂₈ R R' S S') ((assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso (pentagonator S' R' S R) ((𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ assoc R' S R) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₂₈ R R' S S') (assoc (S' ⊗ R') S R ≫ assoc S' R' (S ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ assocInv S' (R' ⊗ S) R ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₂ R R' S S') ((assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₁ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
