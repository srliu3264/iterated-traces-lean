import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headaz

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 27

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 20: cancel pentagonator S' R S R' with step 152 (right, 3 runs)
* reduction step 21: cancel whiskerLeftEquivUnit S' (assocUnit R S R') with step 151 (right, 3 runs)
* reduction step 22: cancel assocNat (𝟙 S') (braid R S) (𝟙 R') with step 150 (right, 3 runs)

Continued in Headbb.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem viaLowerHeadD₈₅_eq_D₈₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₅ R R' S S' = cyclicShiftViaLowerHeadD₈₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₅ cyclicShiftViaLowerHeadD₈₈
  rw [viaLowerHeadD₈₄_eq_D₈₇]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₀₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadM₁₈ R R' S S') (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R S') (𝟙 S) (𝟙 R')).symm ≪≫ whiskerRightIso (tensorIdRight (braid R S') S R') (assocInv (S' ⊗ R) S R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (assocUnit S' (S ⊗ R) R') ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) (assocInv S' (S ⊗ R) R')) ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₀₇ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₁₀₂_eq_L₁₇₃ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₂ R R' S S' = cyclicShiftViaLowerHeadL₁₇₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₂ cyclicShiftViaLowerHeadL₁₇₃ cyclicShiftViaLowerHeadSeg₁₀₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₁₀₃` with `Seg₁₀₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftViaLowerHeadM₁₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₇₃ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₁₀₃_eq_L₁₇₄ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₃ R R' S S' = cyclicShiftViaLowerHeadL₁₇₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₃ cyclicShiftViaLowerHeadL₁₇₄
  rw [viaLowerHeadSeg₁₀₂_eq_L₁₇₃]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₀₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftViaLowerHeadM₁₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₀₇ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₅ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₀₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₇₄_eq_L₁₇₅ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₇₄ R R' S S' = cyclicShiftViaLowerHeadL₁₇₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₇₄ cyclicShiftViaLowerHeadL₁₇₅ cyclicShiftViaLowerHeadL₁₇₃ cyclicShiftViaLowerHeadSeg₁₀₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₁₀₃_eq_L₁₇₅_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₃ R R' S S' = cyclicShiftViaLowerHeadL₁₇₅ R R' S S' := by
  rw [viaLowerHeadSeg₁₀₃_eq_L₁₇₄, viaLowerHeadL₁₇₄_eq_L₁₇₅]

/-- `Seg₁₀₄` with `Seg₁₀₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₆ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadL₁₇₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₁₀₄_eq_L₁₇₆ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₄ R R' S S' = cyclicShiftViaLowerHeadL₁₇₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₄ cyclicShiftViaLowerHeadL₁₇₆
  rw [viaLowerHeadSeg₁₀₃_eq_L₁₇₅_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₀₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₆ R R' S S') ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₀₈ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ (braid R S' ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₀₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₇₆_eq_L₁₇₇ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₇₆ R R' S S' = cyclicShiftViaLowerHeadL₁₇₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₇₆ cyclicShiftViaLowerHeadL₁₇₇ cyclicShiftViaLowerHeadL₁₇₅ cyclicShiftViaLowerHeadSeg₁₀₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₁₀₄_eq_L₁₇₇_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₄ R R' S S' = cyclicShiftViaLowerHeadL₁₇₇ R R' S S' := by
  rw [viaLowerHeadSeg₁₀₄_eq_L₁₇₆, viaLowerHeadL₁₇₆_eq_L₁₇₇]

/-- `Seg₁₀₅` with `Seg₁₀₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₈ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R'))) (cyclicShiftViaLowerHeadL₁₇₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₁₀₅_eq_L₁₇₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₅ R R' S S' = cyclicShiftViaLowerHeadL₁₇₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₅ cyclicShiftViaLowerHeadL₁₇₈
  rw [viaLowerHeadSeg₁₀₄_eq_L₁₇₇_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₁₀ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₀ R R' S S') ((assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R'))) (cyclicShiftViaLowerHeadSeg₁₀₉ R R' S S') ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₇₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₇₈_eq_L₁₇₉ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₇₈ R R' S S' = cyclicShiftViaLowerHeadL₁₇₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₇₈ cyclicShiftViaLowerHeadL₁₇₉ cyclicShiftViaLowerHeadL₁₇₇ cyclicShiftViaLowerHeadSeg₁₁₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₁₀₅_eq_L₁₇₉_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₅ R R' S S' = cyclicShiftViaLowerHeadL₁₇₉ R R' S S' := by
  rw [viaLowerHeadSeg₁₀₅_eq_L₁₇₈, viaLowerHeadL₁₇₈_eq_L₁₇₉]

/-- `Seg₁₀₆` with `Seg₁₀₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₀ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadL₁₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerHeadPair₂₃Y R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₁₀₆_eq_L₁₈₀ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₆ R R' S S' = cyclicShiftViaLowerHeadL₁₈₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₆ cyclicShiftViaLowerHeadL₁₈₀
  rw [viaLowerHeadSeg₁₀₅_eq_L₁₇₉_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₂₉ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerHeadPair₂₃Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₂₉x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerHeadPair₂₃Y R R' S S')) ≪≫ whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) _

theorem viaLowerHeadPair₂₉_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₂₉ R R' S S' = cyclicShiftViaLowerHeadPair₂₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The head path against the mirror reduction, first reduction, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₉g (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerHeadPair₂₉ R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₈₀_eq_F₄₉g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₈₀ R R' S S' = cyclicShiftViaLowerHeadF₄₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₈₀ cyclicShiftViaLowerHeadF₄₉g cyclicShiftViaLowerHeadL₁₇₉ cyclicShiftViaLowerHeadPair₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 21. -/
def cyclicShiftViaLowerHeadF₄₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerHeadPair₂₉x R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₉g_eq_F₄₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₉g R R' S S' = cyclicShiftViaLowerHeadF₄₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₉g cyclicShiftViaLowerHeadF₄₉
  rw [viaLowerHeadPair₂₉_eq]

theorem viaLowerHeadSeg₁₀₆_eq_F₄₉_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₆ R R' S S' = cyclicShiftViaLowerHeadF₄₉ R R' S S' := by
  rw [viaLowerHeadSeg₁₀₆_eq_L₁₈₀, viaLowerHeadL₁₈₀_eq_F₄₉g, viaLowerHeadF₄₉g_eq_F₄₉]

/-- `F₄₈` with `Seg₁₀₆` replaced by `F₄₉`. -/
def cyclicShiftViaLowerHeadD₈₉ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₄₉ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadF₂₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₈_eq_D₈₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₈ R R' S S' = cyclicShiftViaLowerHeadD₈₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₈ cyclicShiftViaLowerHeadD₈₉
  rw [viaLowerHeadSeg₁₀₆_eq_F₄₉_d]

/-- `D₈₆` with `F₄₈` replaced by `D₈₉`. -/
def cyclicShiftViaLowerHeadD₉₀ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₈₉ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R') (cyclicShiftViaLowerHeadSeg₅₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₆_eq_D₉₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₆ R R' S S' = cyclicShiftViaLowerHeadD₉₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₆ cyclicShiftViaLowerHeadD₉₀
  rw [viaLowerHeadF₄₈_eq_D₈₉]

/-- `D₈₇` with `D₈₆` replaced by `D₉₀`. -/
def cyclicShiftViaLowerHeadD₉₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (cyclicShiftViaLowerHeadD₉₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₇_eq_D₉₁ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₇ R R' S S' = cyclicShiftViaLowerHeadD₉₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₇ cyclicShiftViaLowerHeadD₉₁
  rw [viaLowerHeadD₈₆_eq_D₉₀]

/-- `D₈₈` with `D₈₇` replaced by `D₉₁`. -/
def cyclicShiftViaLowerHeadD₉₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadD₉₁ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₆₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₈_eq_D₉₂ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₈ R R' S S' = cyclicShiftViaLowerHeadD₉₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₈ cyclicShiftViaLowerHeadD₉₂
  rw [viaLowerHeadD₈₇_eq_D₉₁]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₃₀ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerLeftEquivUnit S' (assocUnit R S R'))) ≪≫ whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₃₀x (R R' S S' : B) := whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerLeftEquivUnit S' (assocUnit R S R')))

theorem viaLowerHeadPair₃₀_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₃₀ R R' S S' = cyclicShiftViaLowerHeadPair₃₀x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The head path against the mirror reduction, first reduction, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₅₀g (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerHeadPair₂₃Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₃₀ R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₄₉_eq_F₅₀g (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₉ R R' S S' = cyclicShiftViaLowerHeadF₅₀g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₉ cyclicShiftViaLowerHeadF₅₀g cyclicShiftViaLowerHeadPair₂₉x cyclicShiftViaLowerHeadPair₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 21. -/
def cyclicShiftViaLowerHeadF₅₀ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerHeadPair₂₃Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₃₀x R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₅₀g_eq_F₅₀ (R R' S S' : B) : cyclicShiftViaLowerHeadF₅₀g R R' S S' = cyclicShiftViaLowerHeadF₅₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₅₀g cyclicShiftViaLowerHeadF₅₀
  rw [viaLowerHeadPair₃₀_eq]

theorem viaLowerHeadF₄₉_eq_F₅₀_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₉ R R' S S' = cyclicShiftViaLowerHeadF₅₀ R R' S S' := by
  rw [viaLowerHeadF₄₉_eq_F₅₀g, viaLowerHeadF₅₀g_eq_F₅₀]

/-- `D₈₉` with `F₄₉` replaced by `F₅₀`. -/
def cyclicShiftViaLowerHeadD₉₃ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₅₀ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadF₂₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₉_eq_D₉₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₉ R R' S S' = cyclicShiftViaLowerHeadD₉₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₉ cyclicShiftViaLowerHeadD₉₃
  rw [viaLowerHeadF₄₉_eq_F₅₀_d]

/-- `D₉₀` with `D₈₉` replaced by `D₉₃`. -/
def cyclicShiftViaLowerHeadD₉₄ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₉₃ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R') (cyclicShiftViaLowerHeadSeg₅₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₀_eq_D₉₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₀ R R' S S' = cyclicShiftViaLowerHeadD₉₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₀ cyclicShiftViaLowerHeadD₉₄
  rw [viaLowerHeadD₈₉_eq_D₉₃]

/-- `D₉₁` with `D₉₀` replaced by `D₉₄`. -/
def cyclicShiftViaLowerHeadD₉₅ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (cyclicShiftViaLowerHeadD₉₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₁_eq_D₉₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₁ R R' S S' = cyclicShiftViaLowerHeadD₉₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₁ cyclicShiftViaLowerHeadD₉₅
  rw [viaLowerHeadD₉₀_eq_D₉₄]

/-- `D₉₂` with `D₉₁` replaced by `D₉₅`. -/
def cyclicShiftViaLowerHeadD₉₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadD₉₅ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₆₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₂_eq_D₉₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₂ R R' S S' = cyclicShiftViaLowerHeadD₉₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₂ cyclicShiftViaLowerHeadD₉₆
  rw [viaLowerHeadD₉₁_eq_D₉₅]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₁₁ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (cyclicShiftViaLowerHeadPair₂₃Y R R' S S') ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- `F₅₀` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₁ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₅₀_eq_L₁₈₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₅₀ R R' S S' = cyclicShiftViaLowerHeadL₁₈₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₅₀ cyclicShiftViaLowerHeadL₁₈₁ cyclicShiftViaLowerHeadPair₃₀x cyclicShiftViaLowerHeadSeg₁₁₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₉₃` with `F₅₀` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₂ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₈₁ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R'))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadF₂₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₃_eq_L₁₈₂ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₃ R R' S S' = cyclicShiftViaLowerHeadL₁₈₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₃ cyclicShiftViaLowerHeadL₁₈₂
  rw [viaLowerHeadF₅₀_eq_L₁₈₁]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₃₁ (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₃₁x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S')) ≪≫ whiskerRightIso (whiskerLeftEquivUnit S' (assocUnit R S R')) _

theorem viaLowerHeadPair₃₁_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₃₁ R R' S S' = cyclicShiftViaLowerHeadPair₃₁x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The head path against the mirror reduction, first reduction, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₅₁g (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₁₁ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerHeadPair₃₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadF₂₈ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₈₂_eq_F₅₁g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₈₂ R R' S S' = cyclicShiftViaLowerHeadF₅₁g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₈₂ cyclicShiftViaLowerHeadF₅₁g cyclicShiftViaLowerHeadL₁₈₁ cyclicShiftViaLowerHeadPair₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 21. -/
def cyclicShiftViaLowerHeadF₅₁ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₁₁ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerHeadPair₃₁x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadF₂₈ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₅₁g_eq_F₅₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₅₁g R R' S S' = cyclicShiftViaLowerHeadF₅₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₅₁g cyclicShiftViaLowerHeadF₅₁
  rw [viaLowerHeadPair₃₁_eq]

theorem viaLowerHeadD₉₃_eq_F₅₁_d (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₃ R R' S S' = cyclicShiftViaLowerHeadF₅₁ R R' S S' := by
  rw [viaLowerHeadD₉₃_eq_L₁₈₂, viaLowerHeadL₁₈₂_eq_F₅₁g, viaLowerHeadF₅₁g_eq_F₅₁]

/-- `D₉₄` with `D₉₃` replaced by `F₅₁`. -/
def cyclicShiftViaLowerHeadD₉₇ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadF₅₁ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R') (cyclicShiftViaLowerHeadSeg₅₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₄_eq_D₉₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₄ R R' S S' = cyclicShiftViaLowerHeadD₉₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₄ cyclicShiftViaLowerHeadD₉₇
  rw [viaLowerHeadD₉₃_eq_F₅₁_d]

/-- `D₉₅` with `D₉₄` replaced by `D₉₇`. -/
def cyclicShiftViaLowerHeadD₉₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (cyclicShiftViaLowerHeadD₉₇ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₅_eq_D₉₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₅ R R' S S' = cyclicShiftViaLowerHeadD₉₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₅ cyclicShiftViaLowerHeadD₉₈
  rw [viaLowerHeadD₉₄_eq_D₉₇]

/-- `D₉₆` with `D₉₅` replaced by `D₉₈`. -/
def cyclicShiftViaLowerHeadD₉₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadD₉₈ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₆₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₆_eq_D₉₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₆ R R' S S' = cyclicShiftViaLowerHeadD₉₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₆ cyclicShiftViaLowerHeadD₉₉
  rw [viaLowerHeadD₉₅_eq_D₉₈]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₁₂ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R') (whiskerRightIso (cyclicShiftPentR0 R' R S S') ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc (S' ⊗ S) R R') (tensorIdRight (braid S' S) R R').symm ≪≫ (assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ≪⊗≫
    Iso.refl _

/-- `Seg₇₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₃ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R') (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R S R')).symm) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₇₈_eq_L₁₈₃ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₈ R R' S S' = cyclicShiftViaLowerHeadL₁₈₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₈ cyclicShiftViaLowerHeadL₁₈₃ cyclicShiftViaLowerHeadSeg₁₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₂₈` with `Seg₇₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₄ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadL₁₈₃ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R')) ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₈_eq_L₁₈₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₈ R R' S S' = cyclicShiftViaLowerHeadL₁₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₈ cyclicShiftViaLowerHeadL₁₈₄
  rw [viaLowerHeadSeg₇₈_eq_L₁₈₃]

/-- `F₂₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₅ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R') (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R S R')).symm) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₈₄_eq_L₁₈₅ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₈₄ R R' S S' = cyclicShiftViaLowerHeadL₁₈₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₈₄ cyclicShiftViaLowerHeadL₁₈₅ cyclicShiftViaLowerHeadL₁₈₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadF₂₈_eq_L₁₈₅_cut (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₈ R R' S S' = cyclicShiftViaLowerHeadL₁₈₅ R R' S S' := by
  rw [viaLowerHeadF₂₈_eq_L₁₈₄, viaLowerHeadL₁₈₄_eq_L₁₈₅]

/-- `F₅₁` with `F₂₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₆ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₁₁ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (cyclicShiftViaLowerHeadPair₃₁x R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadL₁₈₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₅₁_eq_L₁₈₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₅₁ R R' S S' = cyclicShiftViaLowerHeadL₁₈₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₅₁ cyclicShiftViaLowerHeadL₁₈₆
  rw [viaLowerHeadF₂₈_eq_L₁₈₅_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₂₁ (R R' S S' : B) := (whiskerLeftEquivUnit S' (assocUnit R S R')) ≪≫ ((whiskerLeftEquivUnit S' (assocUnit R S R')).symm)

theorem viaLowerHeadPairC₂₁_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₂₁ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The head path against the mirror reduction, first reduction, reduction step 21 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₅₂g (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₁₁ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPairC₂₁ R R' S S') ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadSeg₁₁₂ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₈₆_eq_F₅₂g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₈₆ R R' S S' = cyclicShiftViaLowerHeadF₅₂g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₈₆ cyclicShiftViaLowerHeadF₅₂g cyclicShiftViaLowerHeadPair₃₁x cyclicShiftViaLowerHeadL₁₈₅ cyclicShiftViaLowerHeadPairC₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 21. -/
def cyclicShiftViaLowerHeadF₅₂ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₁₁ R R' S S') ((braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (cyclicShiftViaLowerHeadM₂₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R') (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadSeg₁₁₂ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₅₂g_eq_F₅₂ (R R' S S' : B) : cyclicShiftViaLowerHeadF₅₂g R R' S S' = cyclicShiftViaLowerHeadF₅₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₅₂g cyclicShiftViaLowerHeadF₅₂
  rw [viaLowerHeadPairC₂₁_eq]

theorem viaLowerHeadF₅₁_eq_F₅₂_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₅₁ R R' S S' = cyclicShiftViaLowerHeadF₅₂ R R' S S' := by
  rw [viaLowerHeadF₅₁_eq_L₁₈₆, viaLowerHeadL₁₈₆_eq_F₅₂g, viaLowerHeadF₅₂g_eq_F₅₂]

/-- `D₉₇` with `F₅₁` replaced by `F₅₂`. -/
def cyclicShiftViaLowerHeadD₁₀₀ (R R' S S' : B) :
    assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadF₅₂ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R') (cyclicShiftViaLowerHeadSeg₅₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₇_eq_D₁₀₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₇ R R' S S' = cyclicShiftViaLowerHeadD₁₀₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₇ cyclicShiftViaLowerHeadD₁₀₀
  rw [viaLowerHeadF₅₁_eq_F₅₂_d]

/-- `D₉₈` with `D₉₇` replaced by `D₁₀₀`. -/
def cyclicShiftViaLowerHeadD₁₀₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (cyclicShiftViaLowerHeadD₁₀₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₈_eq_D₁₀₁ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₈ R R' S S' = cyclicShiftViaLowerHeadD₁₀₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₈ cyclicShiftViaLowerHeadD₁₀₁
  rw [viaLowerHeadD₉₇_eq_D₁₀₀]

/-- `D₉₉` with `D₉₈` replaced by `D₁₀₁`. -/
def cyclicShiftViaLowerHeadD₁₀₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadD₁₀₁ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₆₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₉₉_eq_D₁₀₂ (R R' S S' : B) : cyclicShiftViaLowerHeadD₉₉ R R' S S' = cyclicShiftViaLowerHeadD₁₀₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₉₉ cyclicShiftViaLowerHeadD₁₀₂
  rw [viaLowerHeadD₉₈_eq_D₁₀₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₁₃ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadM₁₈ R R' S S') (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R S') (𝟙 S) (𝟙 R')).symm ≪≫ whiskerRightIso (tensorIdRight (braid R S') S R') (assocInv (S' ⊗ R) S R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (assocUnit S' (S ⊗ R) R') ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₇ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) (assocInv S' (S ⊗ R) R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₁₀₇_eq_L₁₈₇ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₇ R R' S S' = cyclicShiftViaLowerHeadL₁₈₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₇ cyclicShiftViaLowerHeadL₁₈₇ cyclicShiftViaLowerHeadSeg₁₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₁₀₈` with `Seg₁₀₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₈ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftViaLowerHeadM₁₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₈₇ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₁₀₈_eq_L₁₈₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₁₀₈ R R' S S' = cyclicShiftViaLowerHeadL₁₈₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₁₀₈ cyclicShiftViaLowerHeadL₁₈₈
  rw [viaLowerHeadSeg₁₀₇_eq_L₁₈₇]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₁₄ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (cyclicShiftViaLowerHeadM₁₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₁₃ R R' S S') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `Seg₁₀₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₈₉ (R R' S S' : B) :
    assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₁₁₄ R R' S S' ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
