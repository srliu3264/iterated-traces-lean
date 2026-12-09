import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headea

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 106

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 12: slide assocUnit (S ⊗ S') R R' after, then cancel; cancel (assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm with step 30 (right, 1 runs)
* reduction step 13: cancel (assocCounit (S' ⊗ S) R R').symm with step 29 (right, 1 runs)
* reduction step 14: cancel (tensorIdRight (braid S' S) R R').symm with step 28 (right, 1 runs)
* reduction step 15: cancel (assocCounit (S ⊗ S') R R').symm with step 27 (right, 0 runs)
* reduction step 16: cancel (braidInterchange S' R S R').symm with step 32 (right, 1 runs)

Continued in Headec.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

theorem viaLowerHeadD₇₃₁_eq_D₇₃₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₁ R R' S S' = cyclicShiftViaLowerHeadD₇₃₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₁ cyclicShiftViaLowerHeadD₇₃₄
  rw [viaLowerHeadD₇₃₀_eq_F₃₂₂_d]

/-- `D₇₃₂` with `D₇₃₁` replaced by `D₇₃₄`. -/
def cyclicShiftViaLowerHeadD₇₃₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₃₄ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₂_eq_D₇₃₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₂ R R' S S' = cyclicShiftViaLowerHeadD₇₃₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₂ cyclicShiftViaLowerHeadD₇₃₅
  rw [viaLowerHeadD₇₃₁_eq_D₇₃₄]

/-- `D₇₃₃` with `D₇₃₂` replaced by `D₇₃₅`. -/
def cyclicShiftViaLowerHeadD₇₃₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₃₅ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₃_eq_D₇₃₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₃ R R' S S' = cyclicShiftViaLowerHeadD₇₃₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₃ cyclicShiftViaLowerHeadD₇₃₆
  rw [viaLowerHeadD₇₃₂_eq_D₇₃₅]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₁ (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R R') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (assocCounit (S ⊗ S') R R') ≪⊗≫
    Iso.refl _

/-- `Seg₆₄₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₈ (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R') (whiskerRightIso (assocNat (braid S' S) (𝟙 R) (𝟙 R')) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₁ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₄₉_eq_L₁₁₇₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄₉ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₄₉ cyclicShiftViaLowerHeadL₁₁₇₈ cyclicShiftViaLowerHeadSeg₆₅₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₆₅₀` with `Seg₆₄₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₇₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₅₀_eq_L₁₁₇₉ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₀ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₅₀ cyclicShiftViaLowerHeadL₁₁₇₉
  rw [viaLowerHeadSeg₆₄₉_eq_L₁₁₇₈]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₆₅₀` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (assocNat (braid S' S) (𝟙 R) (𝟙 R')) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₇₉_eq_L₁₁₈₀ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₇₉ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₇₉ cyclicShiftViaLowerHeadL₁₁₈₀ cyclicShiftViaLowerHeadL₁₁₇₈ cyclicShiftViaLowerHeadSeg₆₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₆₅₀_eq_L₁₁₈₀_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₀ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₀ R R' S S' := by
  rw [viaLowerHeadSeg₆₅₀_eq_L₁₁₇₉, viaLowerHeadL₁₁₇₉_eq_L₁₁₈₀]

/-- `F₃₂₂` with `Seg₆₅₀` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₁ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₆x R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₈₀ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₂_eq_L₁₁₈₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₂ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₂ cyclicShiftViaLowerHeadL₁₁₈₁
  rw [viaLowerHeadSeg₆₅₀_eq_L₁₁₈₀_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₀₁ (R R' S S' : B) := ((assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ≪≫ (assocNat (braid S' S) (𝟙 R) (𝟙 R'))

theorem viaLowerHeadPairC₁₀₁_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₀₁ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction after the mate forms, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₃g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₀₁ R R' S S') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₈₁_eq_F₃₂₃g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₈₁ R R' S S' = cyclicShiftViaLowerHeadF₃₂₃g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₈₁ cyclicShiftViaLowerHeadF₃₂₃g cyclicShiftViaLowerHeadPair₁₈₆x cyclicShiftViaLowerHeadL₁₁₈₀ cyclicShiftViaLowerHeadPairC₁₀₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 12. -/
def cyclicShiftViaLowerHeadF₃₂₃ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₃g_eq_F₃₂₃ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₃g R R' S S' = cyclicShiftViaLowerHeadF₃₂₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₃g cyclicShiftViaLowerHeadF₃₂₃
  rw [viaLowerHeadPairC₁₀₁_eq]

theorem viaLowerHeadF₃₂₂_eq_F₃₂₃_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₂ R R' S S' = cyclicShiftViaLowerHeadF₃₂₃ R R' S S' := by
  rw [viaLowerHeadF₃₂₂_eq_L₁₁₈₁, viaLowerHeadL₁₁₈₁_eq_F₃₂₃g, viaLowerHeadF₃₂₃g_eq_F₃₂₃]

/-- `D₇₃₄` with `F₃₂₂` replaced by `F₃₂₃`. -/
def cyclicShiftViaLowerHeadD₇₃₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₃ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₄_eq_D₇₃₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₄ R R' S S' = cyclicShiftViaLowerHeadD₇₃₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₄ cyclicShiftViaLowerHeadD₇₃₇
  rw [viaLowerHeadF₃₂₂_eq_F₃₂₃_d]

/-- `D₇₃₅` with `D₇₃₄` replaced by `D₇₃₇`. -/
def cyclicShiftViaLowerHeadD₇₃₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₃₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₅_eq_D₇₃₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₅ R R' S S' = cyclicShiftViaLowerHeadD₇₃₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₅ cyclicShiftViaLowerHeadD₇₃₈
  rw [viaLowerHeadD₇₃₄_eq_D₇₃₇]

/-- `D₇₃₆` with `D₇₃₅` replaced by `D₇₃₈`. -/
def cyclicShiftViaLowerHeadD₇₃₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₃₈ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₆_eq_D₇₃₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₆ R R' S S' = cyclicShiftViaLowerHeadD₇₃₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₆ cyclicShiftViaLowerHeadD₇₃₉
  rw [viaLowerHeadD₇₃₅_eq_D₇₃₈]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₃ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdLeft S' S (braid R R')) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    (braidInterchange S' R S R').symm ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid S' S) R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `Seg₆₄₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₂ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S' ≪⊗≫
    whiskerRightIso ((assocCounit (S' ⊗ S) R R').symm) ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₄₈_eq_L₁₁₈₂ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₄₈ cyclicShiftViaLowerHeadL₁₁₈₂ cyclicShiftViaLowerHeadSeg₆₄₇ cyclicShiftViaLowerHeadSeg₆₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₃₂₃` with `Seg₆₄₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₃ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₈₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (Iso.refl (assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')))) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₃_eq_L₁₁₈₃ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₃ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₃ cyclicShiftViaLowerHeadL₁₁₈₃
  rw [viaLowerHeadSeg₆₄₈_eq_L₁₁₈₂]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₇ (R R' S S' : B) := whiskerRightIso ((assocCounit (S' ⊗ S) R R').symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ((assocCounit (S ⊗ S') R R').symm))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₇x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ((assocCounit (S ⊗ S') R R').symm)) ≪≫ whiskerRightIso ((assocCounit (S' ⊗ S) R R').symm) _

theorem viaLowerHeadPair₁₈₇_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₇ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction after the mate forms, reduction step 13 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₄g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₇ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₈₃_eq_F₃₂₄g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₈₃ R R' S S' = cyclicShiftViaLowerHeadF₃₂₄g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₈₃ cyclicShiftViaLowerHeadF₃₂₄g cyclicShiftViaLowerHeadL₁₁₈₂ cyclicShiftViaLowerHeadPair₁₈₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 13. -/
def cyclicShiftViaLowerHeadF₃₂₄ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₇x R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₄g_eq_F₃₂₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₄g R R' S S' = cyclicShiftViaLowerHeadF₃₂₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₄g cyclicShiftViaLowerHeadF₃₂₄
  rw [viaLowerHeadPair₁₈₇_eq]

theorem viaLowerHeadF₃₂₃_eq_F₃₂₄_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₃ R R' S S' = cyclicShiftViaLowerHeadF₃₂₄ R R' S S' := by
  rw [viaLowerHeadF₃₂₃_eq_L₁₁₈₃, viaLowerHeadL₁₁₈₃_eq_F₃₂₄g, viaLowerHeadF₃₂₄g_eq_F₃₂₄]

/-- `D₇₃₇` with `F₃₂₃` replaced by `F₃₂₄`. -/
def cyclicShiftViaLowerHeadD₇₄₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₄ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₇_eq_D₇₄₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₇ R R' S S' = cyclicShiftViaLowerHeadD₇₄₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₇ cyclicShiftViaLowerHeadD₇₄₀
  rw [viaLowerHeadF₃₂₃_eq_F₃₂₄_d]

/-- `D₇₃₈` with `D₇₃₇` replaced by `D₇₄₀`. -/
def cyclicShiftViaLowerHeadD₇₄₁ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₄₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₈_eq_D₇₄₁ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₈ R R' S S' = cyclicShiftViaLowerHeadD₇₄₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₈ cyclicShiftViaLowerHeadD₇₄₁
  rw [viaLowerHeadD₇₃₇_eq_D₇₄₀]

/-- `D₇₃₉` with `D₇₃₈` replaced by `D₇₄₁`. -/
def cyclicShiftViaLowerHeadD₇₄₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₄₁ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₉_eq_D₇₄₂ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₉ R R' S S' = cyclicShiftViaLowerHeadD₇₄₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₉ cyclicShiftViaLowerHeadD₇₄₂
  rw [viaLowerHeadD₇₃₈_eq_D₇₄₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₄ (R R' S S' : B) :
    (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (assocCounit (S ⊗ S') R R') ≪⊗≫
    Iso.refl _

/-- `Seg₆₅₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₄ (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R R') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₅₁_eq_L₁₁₈₄ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₁ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₅₁ cyclicShiftViaLowerHeadL₁₁₈₄ cyclicShiftViaLowerHeadSeg₆₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₆₅₂` with `Seg₆₅₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₈₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₅₂_eq_L₁₁₈₅ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₅₂ cyclicShiftViaLowerHeadL₁₁₈₅
  rw [viaLowerHeadSeg₆₅₁_eq_L₁₁₈₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₆₅₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (assocCounit (S' ⊗ S) R R') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₈₅_eq_L₁₁₈₆ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₈₅ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₈₅ cyclicShiftViaLowerHeadL₁₁₈₆ cyclicShiftViaLowerHeadL₁₁₈₄ cyclicShiftViaLowerHeadSeg₆₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₆₅₂_eq_L₁₁₈₆_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₂ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₆ R R' S S' := by
  rw [viaLowerHeadSeg₆₅₂_eq_L₁₁₈₅, viaLowerHeadL₁₁₈₅_eq_L₁₁₈₆]

/-- `F₃₂₄` with `Seg₆₅₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₇x R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₈₆ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₄_eq_L₁₁₈₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₄ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₄ cyclicShiftViaLowerHeadL₁₁₈₇
  rw [viaLowerHeadSeg₆₅₂_eq_L₁₁₈₆_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₀₂ (R R' S S' : B) := ((assocCounit (S' ⊗ S) R R').symm) ≪≫ (assocCounit (S' ⊗ S) R R')

theorem viaLowerHeadPairC₁₀₂_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₀₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction after the mate forms, reduction step 13 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₅g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₀₂ R R' S S') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₈₇_eq_F₃₂₅g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₈₇ R R' S S' = cyclicShiftViaLowerHeadF₃₂₅g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₈₇ cyclicShiftViaLowerHeadF₃₂₅g cyclicShiftViaLowerHeadPair₁₈₇x cyclicShiftViaLowerHeadL₁₁₈₆ cyclicShiftViaLowerHeadPairC₁₀₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 13. -/
def cyclicShiftViaLowerHeadF₃₂₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₅g_eq_F₃₂₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₅g R R' S S' = cyclicShiftViaLowerHeadF₃₂₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₅g cyclicShiftViaLowerHeadF₃₂₅
  rw [viaLowerHeadPairC₁₀₂_eq]

theorem viaLowerHeadF₃₂₄_eq_F₃₂₅_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₄ R R' S S' = cyclicShiftViaLowerHeadF₃₂₅ R R' S S' := by
  rw [viaLowerHeadF₃₂₄_eq_L₁₁₈₇, viaLowerHeadL₁₁₈₇_eq_F₃₂₅g, viaLowerHeadF₃₂₅g_eq_F₃₂₅]

/-- `D₇₄₀` with `F₃₂₄` replaced by `F₃₂₅`. -/
def cyclicShiftViaLowerHeadD₇₄₃ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₅ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₀_eq_D₇₄₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₀ R R' S S' = cyclicShiftViaLowerHeadD₇₄₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₀ cyclicShiftViaLowerHeadD₇₄₃
  rw [viaLowerHeadF₃₂₄_eq_F₃₂₅_d]

/-- `D₇₄₁` with `D₇₄₀` replaced by `D₇₄₃`. -/
def cyclicShiftViaLowerHeadD₇₄₄ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₄₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₁_eq_D₇₄₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₁ R R' S S' = cyclicShiftViaLowerHeadD₇₄₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₁ cyclicShiftViaLowerHeadD₇₄₄
  rw [viaLowerHeadD₇₄₀_eq_D₇₄₃]

/-- `D₇₄₂` with `D₇₄₁` replaced by `D₇₄₄`. -/
def cyclicShiftViaLowerHeadD₇₄₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₄₄ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₂_eq_D₇₄₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₂ R R' S S' = cyclicShiftViaLowerHeadD₇₄₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₂ cyclicShiftViaLowerHeadD₇₄₅
  rw [viaLowerHeadD₇₄₁_eq_D₇₄₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₆ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdLeft S' S (braid R R')) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    (braidInterchange S' R S R').symm ≪⊗≫
    Iso.refl _

/-- `Seg₆₅₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₈ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S' ≪⊗≫
    whiskerRightIso ((tensorIdRight (braid S' S) R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₅₃_eq_L₁₁₈₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₃ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₅₃ cyclicShiftViaLowerHeadL₁₁₈₈ cyclicShiftViaLowerHeadSeg₆₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₃₂₅` with `Seg₆₅₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₈₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₈₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (Iso.refl (𝟙 _)) ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₅_eq_L₁₁₈₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₅ R R' S S' = cyclicShiftViaLowerHeadL₁₁₈₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₅ cyclicShiftViaLowerHeadL₁₁₈₉
  rw [viaLowerHeadSeg₆₅₃_eq_L₁₁₈₈]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₈ (R R' S S' : B) := whiskerRightIso ((tensorIdRight (braid S' S) R R').symm) _ ≪≫ whiskerLeftIso _ ((assocCounit (S ⊗ S') R R').symm)

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₈x (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S ⊗ S') R R').symm) ≪≫ whiskerRightIso ((tensorIdRight (braid S' S) R R').symm) _

theorem viaLowerHeadPair₁₈₈_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₈ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₈x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction after the mate forms, reduction step 14 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₆g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₈ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₈₉_eq_F₃₂₆g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₈₉ R R' S S' = cyclicShiftViaLowerHeadF₃₂₆g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₈₉ cyclicShiftViaLowerHeadF₃₂₆g cyclicShiftViaLowerHeadL₁₁₈₈ cyclicShiftViaLowerHeadPair₁₈₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 14. -/
def cyclicShiftViaLowerHeadF₃₂₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₈x R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₆g_eq_F₃₂₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₆g R R' S S' = cyclicShiftViaLowerHeadF₃₂₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₆g cyclicShiftViaLowerHeadF₃₂₆
  rw [viaLowerHeadPair₁₈₈_eq]

theorem viaLowerHeadF₃₂₅_eq_F₃₂₆_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₅ R R' S S' = cyclicShiftViaLowerHeadF₃₂₆ R R' S S' := by
  rw [viaLowerHeadF₃₂₅_eq_L₁₁₈₉, viaLowerHeadL₁₁₈₉_eq_F₃₂₆g, viaLowerHeadF₃₂₆g_eq_F₃₂₆]

/-- `D₇₄₃` with `F₃₂₅` replaced by `F₃₂₆`. -/
def cyclicShiftViaLowerHeadD₇₄₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₆ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₃_eq_D₇₄₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₃ R R' S S' = cyclicShiftViaLowerHeadD₇₄₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₃ cyclicShiftViaLowerHeadD₇₄₆
  rw [viaLowerHeadF₃₂₅_eq_F₃₂₆_d]

/-- `D₇₄₄` with `D₇₄₃` replaced by `D₇₄₆`. -/
def cyclicShiftViaLowerHeadD₇₄₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₄₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₄_eq_D₇₄₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₄ R R' S S' = cyclicShiftViaLowerHeadD₇₄₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₄ cyclicShiftViaLowerHeadD₇₄₇
  rw [viaLowerHeadD₇₄₃_eq_D₇₄₆]

/-- `D₇₄₅` with `D₇₄₄` replaced by `D₇₄₇`. -/
def cyclicShiftViaLowerHeadD₇₄₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₄₇ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₅_eq_D₇₄₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₅ R R' S S' = cyclicShiftViaLowerHeadD₇₄₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₅ cyclicShiftViaLowerHeadD₇₄₈
  rw [viaLowerHeadD₇₄₄_eq_D₇₄₇]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (assocCounit (S ⊗ S') R R') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₆₅₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₉₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₅₅_eq_L₁₁₉₀ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅₅ R R' S S' = cyclicShiftViaLowerHeadL₁₁₉₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₅₅ cyclicShiftViaLowerHeadL₁₁₉₀ cyclicShiftViaLowerHeadSeg₆₅₄ cyclicShiftViaLowerHeadSeg₆₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₃₂₆` with `Seg₆₅₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₉₁ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₈x R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₉₀ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₆_eq_L₁₁₉₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₆ R R' S S' = cyclicShiftViaLowerHeadL₁₁₉₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₆ cyclicShiftViaLowerHeadL₁₁₉₁
  rw [viaLowerHeadSeg₆₅₅_eq_L₁₁₉₀]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₀₃ (R R' S S' : B) := ((tensorIdRight (braid S' S) R R').symm) ≪≫ (tensorIdRight (braid S' S) R R')

theorem viaLowerHeadPairC₁₀₃_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₀₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction after the mate forms, reduction step 14 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₇g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₀₃ R R' S S') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₇ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₉₁_eq_F₃₂₇g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₉₁ R R' S S' = cyclicShiftViaLowerHeadF₃₂₇g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₉₁ cyclicShiftViaLowerHeadF₃₂₇g cyclicShiftViaLowerHeadPair₁₈₈x cyclicShiftViaLowerHeadL₁₁₉₀ cyclicShiftViaLowerHeadPairC₁₀₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 14. -/
def cyclicShiftViaLowerHeadF₃₂₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso ((assocCounit (S ⊗ S') R R').symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (Iso.refl ((braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₇ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₇g_eq_F₃₂₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₇g R R' S S' = cyclicShiftViaLowerHeadF₃₂₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₇g cyclicShiftViaLowerHeadF₃₂₇
  rw [viaLowerHeadPairC₁₀₃_eq]

theorem viaLowerHeadF₃₂₆_eq_F₃₂₇_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₆ R R' S S' = cyclicShiftViaLowerHeadF₃₂₇ R R' S S' := by
  rw [viaLowerHeadF₃₂₆_eq_L₁₁₉₁, viaLowerHeadL₁₁₉₁_eq_F₃₂₇g, viaLowerHeadF₃₂₇g_eq_F₃₂₇]

/-- `D₇₄₆` with `F₃₂₆` replaced by `F₃₂₇`. -/
def cyclicShiftViaLowerHeadD₇₄₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₇ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₆_eq_D₇₄₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₆ R R' S S' = cyclicShiftViaLowerHeadD₇₄₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₆ cyclicShiftViaLowerHeadD₇₄₉
  rw [viaLowerHeadF₃₂₆_eq_F₃₂₇_d]

/-- `D₇₄₇` with `D₇₄₆` replaced by `D₇₄₉`. -/
def cyclicShiftViaLowerHeadD₇₅₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₄₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₇_eq_D₇₅₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₇ R R' S S' = cyclicShiftViaLowerHeadD₇₅₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₇ cyclicShiftViaLowerHeadD₇₅₀
  rw [viaLowerHeadD₇₄₆_eq_D₇₄₉]

/-- `D₇₄₈` with `D₇₄₇` replaced by `D₇₅₀`. -/
def cyclicShiftViaLowerHeadD₇₅₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₅₀ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₈_eq_D₇₅₁ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₈ R R' S S' = cyclicShiftViaLowerHeadD₇₅₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₈ cyclicShiftViaLowerHeadD₇₅₁
  rw [viaLowerHeadD₇₄₇_eq_D₇₅₀]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₀₄ (R R' S S' : B) := ((assocCounit (S ⊗ S') R R').symm) ≪≫ (assocCounit (S ⊗ S') R R')

theorem viaLowerHeadPairC₁₀₄_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₀₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction after the mate forms, reduction step 15 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₈g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₀₄ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₂₇_eq_F₃₂₈g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₇ R R' S S' = cyclicShiftViaLowerHeadF₃₂₈g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₇ cyclicShiftViaLowerHeadF₃₂₈g cyclicShiftViaLowerHeadSeg₆₅₇ cyclicShiftViaLowerHeadPairC₁₀₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 15. -/
def cyclicShiftViaLowerHeadF₃₂₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₅₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₈g_eq_F₃₂₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₈g R R' S S' = cyclicShiftViaLowerHeadF₃₂₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₈g cyclicShiftViaLowerHeadF₃₂₈
  rw [viaLowerHeadPairC₁₀₄_eq]

theorem viaLowerHeadF₃₂₇_eq_F₃₂₈_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₇ R R' S S' = cyclicShiftViaLowerHeadF₃₂₈ R R' S S' := by
  rw [viaLowerHeadF₃₂₇_eq_F₃₂₈g, viaLowerHeadF₃₂₈g_eq_F₃₂₈]

/-- `D₇₄₉` with `F₃₂₇` replaced by `F₃₂₈`. -/
def cyclicShiftViaLowerHeadD₇₅₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₈ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₄₉_eq_D₇₅₂ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₄₉ R R' S S' = cyclicShiftViaLowerHeadD₇₅₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₄₉ cyclicShiftViaLowerHeadD₇₅₂
  rw [viaLowerHeadF₃₂₇_eq_F₃₂₈_d]

/-- `D₇₅₀` with `D₇₄₉` replaced by `D₇₅₂`. -/
def cyclicShiftViaLowerHeadD₇₅₃ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₅₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₅₀_eq_D₇₅₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₅₀ R R' S S' = cyclicShiftViaLowerHeadD₇₅₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₅₀ cyclicShiftViaLowerHeadD₇₅₃
  rw [viaLowerHeadD₇₄₉_eq_D₇₅₂]

/-- `D₇₅₁` with `D₇₅₀` replaced by `D₇₅₃`. -/
def cyclicShiftViaLowerHeadD₇₅₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₅₃ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₅₁_eq_D₇₅₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₅₁ R R' S S' = cyclicShiftViaLowerHeadD₇₅₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₅₁ cyclicShiftViaLowerHeadD₇₅₄
  rw [viaLowerHeadD₇₅₀_eq_D₇₅₃]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₉ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) ((braidInterchange S' R S R').symm)) ≪≫ whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₉x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) ((braidInterchange S' R S R').symm))

theorem viaLowerHeadPair₁₈₉_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₉ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₉x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The end junction after the mate forms, reduction step 16 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₉g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (tensorIdLeft S' S (braid R R')) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)))) ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₈₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₂₈_eq_F₃₂₉g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₈ R R' S S' = cyclicShiftViaLowerHeadF₃₂₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₈ cyclicShiftViaLowerHeadF₃₂₉g cyclicShiftViaLowerHeadSeg₆₅₆ cyclicShiftViaLowerHeadPair₁₈₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 16. -/
def cyclicShiftViaLowerHeadF₃₂₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (whiskerRightIso (tensorIdLeft S' S (braid R R')) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)))) ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₈₉x R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₉g_eq_F₃₂₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₉g R R' S S' = cyclicShiftViaLowerHeadF₃₂₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₉g cyclicShiftViaLowerHeadF₃₂₉
  rw [viaLowerHeadPair₁₈₉_eq]

theorem viaLowerHeadF₃₂₈_eq_F₃₂₉_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₈ R R' S S' = cyclicShiftViaLowerHeadF₃₂₉ R R' S S' := by
  rw [viaLowerHeadF₃₂₈_eq_F₃₂₉g, viaLowerHeadF₃₂₉g_eq_F₃₂₉]

/-- `D₇₅₂` with `F₃₂₈` replaced by `F₃₂₉`. -/
def cyclicShiftViaLowerHeadD₇₅₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₉ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₅₂_eq_D₇₅₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₅₂ R R' S S' = cyclicShiftViaLowerHeadD₇₅₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₅₂ cyclicShiftViaLowerHeadD₇₅₅
  rw [viaLowerHeadF₃₂₈_eq_F₃₂₉_d]

/-- `D₇₅₃` with `D₇₅₂` replaced by `D₇₅₅`. -/
def cyclicShiftViaLowerHeadD₇₅₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₅₅ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₅₃_eq_D₇₅₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₅₃ R R' S S' = cyclicShiftViaLowerHeadD₇₅₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₅₃ cyclicShiftViaLowerHeadD₇₅₆
  rw [viaLowerHeadD₇₅₂_eq_D₇₅₅]

/-- `D₇₅₄` with `D₇₅₃` replaced by `D₇₅₆`. -/
def cyclicShiftViaLowerHeadD₇₅₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₅₆ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₅₄_eq_D₇₅₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₅₄ R R' S S' = cyclicShiftViaLowerHeadD₇₅₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₅₄ cyclicShiftViaLowerHeadD₇₅₇
  rw [viaLowerHeadD₇₅₃_eq_D₇₅₆]

end BraidedMonoidalBicategory
end Cattrace
