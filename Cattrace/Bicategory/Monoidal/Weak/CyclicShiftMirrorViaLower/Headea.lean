import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headdz

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 105

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 8: cancel whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis with step 67 (right, 1 runs)
* reduction step 9: cancel assocNat (𝟙 S) (braid S' R') (𝟙 R) with step 66 (right, 1 runs)
* reduction step 10: slide assocCounit (R' ⊗ S) S' R before, then cancel; cancel assocNat (braid R' S) (𝟙 S') (𝟙 R) with step 3 (right, 1 runs)
* reduction step 11: cancel assocUnit (S ⊗ R') S' R with step 2 (right, 1 runs)
* reduction step 12: slide assocUnit (S ⊗ S') R R' after, then cancel; cancel (assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm with step 30 (right, 1 runs)

Continued in Headeb.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₆₇_eq_F₃₁₃g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₆₇ R R' S S' = cyclicShiftViaLowerHeadF₃₁₃g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₆₇ cyclicShiftViaLowerHeadF₃₁₃g cyclicShiftViaLowerHeadPair₁₈₂x cyclicShiftViaLowerHeadL₁₁₆₆ cyclicShiftViaLowerHeadPairC₉₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 8. -/
def cyclicShiftViaLowerHeadF₃₁₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₃₄ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₂Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₆ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₃g_eq_F₃₁₃ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₃g R R' S S' = cyclicShiftViaLowerHeadF₃₁₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₃g cyclicShiftViaLowerHeadF₃₁₃
  rw [viaLowerHeadPairC₉₇_eq]

/-- `Seg₆₃₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₆₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (assocNat (𝟙 S) (braid S' R') (𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₃₄_eq_L₁₁₆₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₃₄ R R' S S' = cyclicShiftViaLowerHeadL₁₁₆₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₃₄ cyclicShiftViaLowerHeadL₁₁₆₈ cyclicShiftViaLowerHeadSeg₆₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₃₁₃` with `Seg₆₃₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₆₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₆₈ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₂Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₆ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₃_eq_L₁₁₆₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₃ R R' S S' = cyclicShiftViaLowerHeadL₁₁₆₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₃ cyclicShiftViaLowerHeadL₁₁₆₉
  rw [viaLowerHeadSeg₆₃₄_eq_L₁₁₆₈]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerHeadPair₁₈₃Y (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₈₂Y R R' S S' ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₃ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) (assocNat (𝟙 S) (braid S' R') (𝟙 R))) ≪≫ whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₃x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R)) (assocNat (𝟙 S) (braid S' R') (𝟙 R)))

theorem viaLowerHeadPair₁₈₃_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₃ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₃x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The end junction after the mate forms, reduction step 9 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₁₄g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₆ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₆₉_eq_F₃₁₄g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₆₉ R R' S S' = cyclicShiftViaLowerHeadF₃₁₄g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₆₉ cyclicShiftViaLowerHeadF₃₁₄g cyclicShiftViaLowerHeadL₁₁₆₈ cyclicShiftViaLowerHeadPair₁₈₃ cyclicShiftViaLowerHeadPair₁₈₃Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 9. -/
def cyclicShiftViaLowerHeadF₃₁₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃x R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₆ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₄g_eq_F₃₁₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₄g R R' S S' = cyclicShiftViaLowerHeadF₃₁₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₄g cyclicShiftViaLowerHeadF₃₁₄
  rw [viaLowerHeadPair₁₈₃_eq]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₉₈ (R R' S S' : B) := (assocNat (𝟙 S) (braid S' R') (𝟙 R)) ≪≫ ((assocNat (𝟙 S) (braid S' R') (𝟙 R)).symm)

theorem viaLowerHeadPairC₉₈_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₉₈ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The end junction after the mate forms, reduction step 9 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₁₅g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₉₈ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₁₄_eq_F₃₁₅g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₄ R R' S S' = cyclicShiftViaLowerHeadF₃₁₅g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₄ cyclicShiftViaLowerHeadF₃₁₅g cyclicShiftViaLowerHeadPair₁₈₃x cyclicShiftViaLowerHeadSeg₆₄₆ cyclicShiftViaLowerHeadPairC₉₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 9. -/
def cyclicShiftViaLowerHeadF₃₁₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₅g_eq_F₃₁₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₅g R R' S S' = cyclicShiftViaLowerHeadF₃₁₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₅g cyclicShiftViaLowerHeadF₃₁₅
  rw [viaLowerHeadPairC₉₈_eq]

/-- The end junction after the mate forms, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₁₆g (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R) (whiskerRightIso (assocNat (braid R' S) (𝟙 S') (𝟙 R)) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (α_ (assoc (R' ⊗ S) S' R) (assocInv (R' ⊗ S) S' R) (assoc (R' ⊗ S) S' R) ≪≫ whiskerLeftIso (assoc (R' ⊗ S) S' R) (assocCounit (R' ⊗ S) S' R) ≪≫ ρ_ (assoc (R' ⊗ S) S' R) ≪≫ (λ_ (assoc (R' ⊗ S) S' R)).symm) ((braid R' S ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    cyclicShiftViaLowerHeadPair₉₉Y R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₄₁_eq_F₃₁₆g (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S' = cyclicShiftViaLowerHeadF₃₁₆g R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₄₁ cyclicShiftViaLowerHeadF₃₁₆g vmate
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 10. -/
def cyclicShiftViaLowerHeadF₃₁₆ (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R) ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R) (whiskerRightIso (assocNat (braid R' S) (𝟙 S') (𝟙 R)) (assocInv (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) (assoc (R' ⊗ S) S' R)) ((braid R' S ⊗ₘ (𝟙 S' ⊗ₘ 𝟙 R)) ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    cyclicShiftViaLowerHeadPair₉₉Y R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₆g_eq_F₃₁₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₆g R R' S S' = cyclicShiftViaLowerHeadF₃₁₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₆g cyclicShiftViaLowerHeadF₃₁₆
  rw [show α_ (assoc (R' ⊗ S) S' R) (assocInv (R' ⊗ S) S' R) (assoc (R' ⊗ S) S' R) ≪≫ whiskerLeftIso (assoc (R' ⊗ S) S' R) (assocCounit (R' ⊗ S) S' R) ≪≫ ρ_ (assoc (R' ⊗ S) S' R) ≪≫ (λ_ (assoc (R' ⊗ S) S' R)).symm = whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) (assoc (R' ⊗ S) S' R) from (whiskerRightIso_unit_symm_eq_of_triangle (assocUnit (R' ⊗ S) S' R) (assocCounit (R' ⊗ S) S' R) (assocUnit_assocCounit_left (R' ⊗ S) S' R)).symm]

theorem viaLowerHeadSeg₆₄₁_eq_F₃₁₆_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄₁ R R' S S' = cyclicShiftViaLowerHeadF₃₁₆ R R' S S' := by
  rw [viaLowerHeadSeg₆₄₁_eq_F₃₁₆g, viaLowerHeadF₃₁₆g_eq_F₃₁₆]

/-- `F₃₁₅` with `Seg₆₄₁` replaced by `F₃₁₆`. -/
def cyclicShiftViaLowerHeadD₇₂₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₁₆ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₅_eq_D₇₂₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₅ R R' S S' = cyclicShiftViaLowerHeadD₇₂₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₅ cyclicShiftViaLowerHeadD₇₂₄
  rw [viaLowerHeadSeg₆₄₁_eq_F₃₁₆_d]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₄ (R R' S S' : B) := whiskerLeftIso _ (assocNat (braid R' S) (𝟙 S') (𝟙 R)) ≪≫ whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₄x (R R' S S' : B) := whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) _ ≪≫ whiskerLeftIso _ (assocNat (braid R' S) (𝟙 S') (𝟙 R))

theorem viaLowerHeadPair₁₈₄_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₄ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The end junction after the mate forms, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₁₇g (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₄ R R' S S') (assocInv (S ⊗ R') S' R) ≪⊗≫
    cyclicShiftViaLowerHeadPair₉₉Y R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₁₆_eq_F₃₁₇g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₆ R R' S S' = cyclicShiftViaLowerHeadF₃₁₇g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₆ cyclicShiftViaLowerHeadF₃₁₇g cyclicShiftViaLowerHeadPair₁₈₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 10. -/
def cyclicShiftViaLowerHeadF₃₁₇ (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₄x R R' S S') (assocInv (S ⊗ R') S' R) ≪⊗≫
    cyclicShiftViaLowerHeadPair₉₉Y R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₇g_eq_F₃₁₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₇g R R' S S' = cyclicShiftViaLowerHeadF₃₁₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₇g cyclicShiftViaLowerHeadF₃₁₇
  rw [viaLowerHeadPair₁₈₄_eq]

theorem viaLowerHeadF₃₁₆_eq_F₃₁₇_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₆ R R' S S' = cyclicShiftViaLowerHeadF₃₁₇ R R' S S' := by
  rw [viaLowerHeadF₃₁₆_eq_F₃₁₇g, viaLowerHeadF₃₁₇g_eq_F₃₁₇]

/-- `D₇₂₄` with `F₃₁₆` replaced by `F₃₁₇`. -/
def cyclicShiftViaLowerHeadD₇₂₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₁₇ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₂₄_eq_D₇₂₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₄ R R' S S' = cyclicShiftViaLowerHeadD₇₂₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₂₄ cyclicShiftViaLowerHeadD₇₂₅
  rw [viaLowerHeadF₃₁₆_eq_F₃₁₇_d]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₉₉ (R R' S S' : B) := (assocNat (braid R' S) (𝟙 S') (𝟙 R)) ≪≫ ((assocNat (braid R' S) (𝟙 S') (𝟙 R)).symm)

theorem viaLowerHeadPairC₉₉_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₉₉ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The end junction after the mate forms, reduction step 10 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₁₈g (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPairC₉₉ R R' S S') (assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ R') S' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₁₇_eq_F₃₁₈g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₇ R R' S S' = cyclicShiftViaLowerHeadF₃₁₈g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₇ cyclicShiftViaLowerHeadF₃₁₈g cyclicShiftViaLowerHeadPair₁₈₄x cyclicShiftViaLowerHeadPair₉₉Y cyclicShiftViaLowerHeadPairC₉₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 10. -/
def cyclicShiftViaLowerHeadF₃₁₈ (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerRightIso (Iso.refl (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R)) (assocInv (S ⊗ R') S' R) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ R') S' R).symm) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₈g_eq_F₃₁₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₈g R R' S S' = cyclicShiftViaLowerHeadF₃₁₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₈g cyclicShiftViaLowerHeadF₃₁₈
  rw [viaLowerHeadPairC₉₉_eq]

theorem viaLowerHeadF₃₁₇_eq_F₃₁₈_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₇ R R' S S' = cyclicShiftViaLowerHeadF₃₁₈ R R' S S' := by
  rw [viaLowerHeadF₃₁₇_eq_F₃₁₈g, viaLowerHeadF₃₁₈g_eq_F₃₁₈]

/-- `D₇₂₅` with `F₃₁₇` replaced by `F₃₁₈`. -/
def cyclicShiftViaLowerHeadD₇₂₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₁₈ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₂₅_eq_D₇₂₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₅ R R' S S' = cyclicShiftViaLowerHeadD₇₂₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₂₅ cyclicShiftViaLowerHeadD₇₂₆
  rw [viaLowerHeadF₃₁₇_eq_F₃₁₈_d]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₅ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R)) ≪≫ whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₅x (R R' S S' : B) := whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (assocUnit (S ⊗ R') S' R))

theorem viaLowerHeadPair₁₈₅_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₅ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₅x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The end junction after the mate forms, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₁₉g (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₈₅ R R' S S' ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ R') S' R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₁₈_eq_F₃₁₉g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₈ R R' S S' = cyclicShiftViaLowerHeadF₃₁₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₈ cyclicShiftViaLowerHeadF₃₁₉g cyclicShiftViaLowerHeadPair₁₈₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 11. -/
def cyclicShiftViaLowerHeadF₃₁₉ (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₈₅x R R' S S' ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ((assocUnit (S ⊗ R') S' R).symm) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₁₉g_eq_F₃₁₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₉g R R' S S' = cyclicShiftViaLowerHeadF₃₁₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₉g cyclicShiftViaLowerHeadF₃₁₉
  rw [viaLowerHeadPair₁₈₅_eq]

theorem viaLowerHeadF₃₁₈_eq_F₃₁₉_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₈ R R' S S' = cyclicShiftViaLowerHeadF₃₁₉ R R' S S' := by
  rw [viaLowerHeadF₃₁₈_eq_F₃₁₉g, viaLowerHeadF₃₁₉g_eq_F₃₁₉]

/-- `D₇₂₆` with `F₃₁₈` replaced by `F₃₁₉`. -/
def cyclicShiftViaLowerHeadD₇₂₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₁₉ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₂₆_eq_D₇₂₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₆ R R' S S' = cyclicShiftViaLowerHeadD₇₂₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₂₆ cyclicShiftViaLowerHeadD₇₂₇
  rw [viaLowerHeadF₃₁₈_eq_F₃₁₉_d]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₀₀ (R R' S S' : B) := (assocUnit (S ⊗ R') S' R) ≪≫ ((assocUnit (S ⊗ R') S' R).symm)

theorem viaLowerHeadPairC₁₀₀_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₀₀ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The end junction after the mate forms, reduction step 11 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₀g (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadPairC₁₀₀ R R' S S') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₁₉_eq_F₃₂₀g (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₉ R R' S S' = cyclicShiftViaLowerHeadF₃₂₀g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₁₉ cyclicShiftViaLowerHeadF₃₂₀g cyclicShiftViaLowerHeadPair₁₈₅x cyclicShiftViaLowerHeadPairC₁₀₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 11. -/
def cyclicShiftViaLowerHeadF₃₂₀ (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocUnit (R' ⊗ S) S' R).symm) (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R)) (Iso.refl (𝟙 _)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₀g_eq_F₃₂₀ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₀g R R' S S' = cyclicShiftViaLowerHeadF₃₂₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₀g cyclicShiftViaLowerHeadF₃₂₀
  rw [viaLowerHeadPairC₁₀₀_eq]

theorem viaLowerHeadF₃₁₉_eq_F₃₂₀_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₁₉ R R' S S' = cyclicShiftViaLowerHeadF₃₂₀ R R' S S' := by
  rw [viaLowerHeadF₃₁₉_eq_F₃₂₀g, viaLowerHeadF₃₂₀g_eq_F₃₂₀]

/-- `D₇₂₇` with `F₃₁₉` replaced by `F₃₂₀`. -/
def cyclicShiftViaLowerHeadD₇₂₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₂₇_eq_D₇₂₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₇ R R' S S' = cyclicShiftViaLowerHeadD₇₂₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₂₇ cyclicShiftViaLowerHeadD₇₂₈
  rw [viaLowerHeadF₃₁₉_eq_F₃₂₀_d]

/-- The end junction after the mate forms, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₁g (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit (S ⊗ S') R R') (assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R') (whiskerRightIso (assocNat (braid S' S) (𝟙 R) (𝟙 R')) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R R') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (assocCounit (S ⊗ S') R R') ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadN₁₄_eq_F₃₂₁g (R R' S S' : B) : cyclicShiftViaLowerHeadN₁₄ R R' S S' = cyclicShiftViaLowerHeadF₃₂₁g R R' S S' := by
  unfold cyclicShiftViaLowerHeadN₁₄ cyclicShiftViaLowerHeadF₃₂₁g vmate
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 12. -/
def cyclicShiftViaLowerHeadF₃₂₁ (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (λ_ (assoc (S ⊗ S') R R') ≪≫ (ρ_ (assoc (S ⊗ S') R R')).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R R') ((assocCounit (S ⊗ S') R R').symm) ≪≫ (α_ (assoc (S ⊗ S') R R') (assocInv (S ⊗ S') R R') (assoc (S ⊗ S') R R')).symm) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R') (whiskerRightIso (assocNat (braid S' S) (𝟙 R) (𝟙 R')) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R R') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (assocCounit (S ⊗ S') R R') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₁g_eq_F₃₂₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₁g R R' S S' = cyclicShiftViaLowerHeadF₃₂₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₁g cyclicShiftViaLowerHeadF₃₂₁
  rw [show whiskerRightIso (assocUnit (S ⊗ S') R R') (assoc (S ⊗ S') R R') = λ_ (assoc (S ⊗ S') R R') ≪≫ (ρ_ (assoc (S ⊗ S') R R')).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R R') ((assocCounit (S ⊗ S') R R').symm) ≪≫ (α_ (assoc (S ⊗ S') R R') (assocInv (S ⊗ S') R R') (assoc (S ⊗ S') R R')).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S ⊗ S') R R') (assocCounit (S ⊗ S') R R') (assocUnit_assocCounit_left (S ⊗ S') R R')]

theorem viaLowerHeadN₁₄_eq_F₃₂₁_d (R R' S S' : B) : cyclicShiftViaLowerHeadN₁₄ R R' S S' = cyclicShiftViaLowerHeadF₃₂₁ R R' S S' := by
  rw [viaLowerHeadN₁₄_eq_F₃₂₁g, viaLowerHeadF₃₂₁g_eq_F₃₂₁]

/-- `Seg₆₃₇` with `N₁₄` replaced by `F₃₂₁`. -/
def cyclicShiftViaLowerHeadD₇₂₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadF₃₂₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₃₇_eq_D₇₂₉ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₃₇ R R' S S' = cyclicShiftViaLowerHeadD₇₂₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₃₇ cyclicShiftViaLowerHeadD₇₂₉
  rw [viaLowerHeadN₁₄_eq_F₃₂₁_d]

/-- `Seg₆₄₀` with `Seg₆₃₇` replaced by `D₇₂₉`. -/
def cyclicShiftViaLowerHeadD₇₃₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₀₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₂₉ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₄₀_eq_D₇₃₀ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄₀ R R' S S' = cyclicShiftViaLowerHeadD₇₃₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₄₀ cyclicShiftViaLowerHeadD₇₃₀
  rw [viaLowerHeadSeg₆₃₇_eq_D₇₂₉]

/-- `Pair₁₈₂Y` with `Seg₆₄₀` replaced by `D₇₃₀`. -/
def cyclicShiftViaLowerHeadD₇₃₁ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₃₀ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadPair₁₈₂Y_eq_D₇₃₁ (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₂Y R R' S S' = cyclicShiftViaLowerHeadD₇₃₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadPair₁₈₂Y cyclicShiftViaLowerHeadD₇₃₁
  rw [viaLowerHeadSeg₆₄₀_eq_D₇₃₀]

/-- `Pair₁₈₃Y` with `Pair₁₈₂Y` replaced by `D₇₃₁`. -/
def cyclicShiftViaLowerHeadD₇₃₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadD₇₃₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadPair₁₈₃Y_eq_D₇₃₂ (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₃Y R R' S S' = cyclicShiftViaLowerHeadD₇₃₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadPair₁₈₃Y cyclicShiftViaLowerHeadD₇₃₂
  rw [viaLowerHeadPair₁₈₂Y_eq_D₇₃₁]

/-- `D₇₂₈` with `Pair₁₈₃Y` replaced by `D₇₃₂`. -/
def cyclicShiftViaLowerHeadD₇₃₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₀ R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadD₆₉₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₃₂ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₄₁₈ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₂₈_eq_D₇₃₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₈ R R' S S' = cyclicShiftViaLowerHeadD₇₃₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₂₈ cyclicShiftViaLowerHeadD₇₃₃
  rw [viaLowerHeadPair₁₈₃Y_eq_D₇₃₂]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₄₇ (R R' S S' : B) :
    (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    (tensorIdRight (braid S' S) R R').symm ≪⊗≫
    whiskerRightIso ((assocCounit (S' ⊗ S) R R').symm) ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₆₀₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₀ (R R' S S' : B) :
    (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₄₇ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R') ((assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₀₇_eq_L₁₁₇₀ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₀₇ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₀₇ cyclicShiftViaLowerHeadL₁₁₇₀ cyclicShiftViaLowerHeadSeg₆₄₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₆₀₉` with `Seg₆₀₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₁ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdLeft S' S (braid R R')) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    (braidInterchange S' R S R').symm ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₇₀ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₀₉_eq_L₁₁₇₁ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₀₉ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₀₉ cyclicShiftViaLowerHeadL₁₁₇₁
  rw [viaLowerHeadSeg₆₀₇_eq_L₁₁₇₀]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₄₈ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ S) R R' ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorIdLeft S' S (braid R R')) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    (braidInterchange S' R S R').symm ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄₇ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `Seg₆₀₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₂ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R') (whiskerRightIso ((assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₇₁_eq_L₁₁₇₂ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₇₁ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₇₁ cyclicShiftViaLowerHeadL₁₁₇₂ cyclicShiftViaLowerHeadL₁₁₇₀ cyclicShiftViaLowerHeadSeg₆₄₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₆₀₉_eq_L₁₁₇₂_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₀₉ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₂ R R' S S' := by
  rw [viaLowerHeadSeg₆₀₉_eq_L₁₁₇₁, viaLowerHeadL₁₁₇₁_eq_L₁₁₇₂]

/-- `D₇₃₀` with `Seg₆₀₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₃ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₇₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₂₉ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₃₀_eq_L₁₁₇₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₀ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₃₀ cyclicShiftViaLowerHeadL₁₁₇₃
  rw [viaLowerHeadSeg₆₀₉_eq_L₁₁₇₂_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₄₉ (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R') (whiskerRightIso (assocNat (braid S' S) (𝟙 R) (𝟙 R')) (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R')) ≪⊗≫
    whiskerRightIso (assocCounit (S' ⊗ S) R R') ((braid S' S ⊗ₘ (𝟙 R ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerRightIso (tensorIdRight (braid S' S) R R') (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (assocCounit (S ⊗ S') R R') ≪⊗≫
    Iso.refl _

/-- `F₃₂₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₄ (R R' S S' : B) :
    assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (λ_ (assoc (S ⊗ S') R R') ≪≫ (ρ_ (assoc (S ⊗ S') R R')).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R R') ((assocCounit (S ⊗ S') R R').symm) ≪≫ (α_ (assoc (S ⊗ S') R R') (assocInv (S ⊗ S') R R') (assoc (S ⊗ S') R R')).symm) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₄₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₃₂₁_eq_L₁₁₇₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₁ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₁ cyclicShiftViaLowerHeadL₁₁₇₄ cyclicShiftViaLowerHeadSeg₆₄₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₇₂₉` with `F₃₂₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₇₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₇₂₉_eq_L₁₁₇₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₉ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₇₂₉ cyclicShiftViaLowerHeadL₁₁₇₅
  rw [viaLowerHeadF₃₂₁_eq_L₁₁₇₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₅₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₄₉ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₇₁₂ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `D₇₂₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (λ_ (assoc (S ⊗ S') R R') ≪≫ (ρ_ (assoc (S ⊗ S') R R')).symm ≪≫ whiskerLeftIso (assoc (S ⊗ S') R R') ((assocCounit (S ⊗ S') R R').symm) ≪≫ (α_ (assoc (S ⊗ S') R R') (assocInv (S ⊗ S') R R') (assoc (S ⊗ S') R R')).symm) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₅₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₇₅_eq_L₁₁₇₆ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₇₅ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₇₅ cyclicShiftViaLowerHeadL₁₁₇₆ cyclicShiftViaLowerHeadL₁₁₇₄ cyclicShiftViaLowerHeadSeg₆₅₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadD₇₂₉_eq_L₁₁₇₆_cut (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₂₉ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₆ R R' S S' := by
  rw [viaLowerHeadD₇₂₉_eq_L₁₁₇₅, viaLowerHeadL₁₁₇₅_eq_L₁₁₇₆]

/-- `D₇₃₀` with `D₇₂₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₇₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadL₁₁₇₂ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₇₆ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadL₁₁₇₃_eq_L₁₁₇₇ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₇₃ R R' S S' = cyclicShiftViaLowerHeadL₁₁₇₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₇₃ cyclicShiftViaLowerHeadL₁₁₇₇
  rw [viaLowerHeadD₇₂₉_eq_L₁₁₇₆_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₈₆ (R R' S S' : B) := whiskerRightIso ((assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) _ ≪≫ whiskerLeftIso _ ((assocCounit (S ⊗ S') R R').symm)

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₈₆x (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S ⊗ S') R R').symm) ≪≫ whiskerRightIso ((assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) _

theorem viaLowerHeadPair₁₈₆_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₈₆ R R' S S' = cyclicShiftViaLowerHeadPair₁₈₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction after the mate forms, reduction step 12 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₃₂₂g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₆ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₀ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₇₇_eq_F₃₂₂g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₇₇ R R' S S' = cyclicShiftViaLowerHeadF₃₂₂g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₇₇ cyclicShiftViaLowerHeadF₃₂₂g cyclicShiftViaLowerHeadL₁₁₇₂ cyclicShiftViaLowerHeadL₁₁₇₆ cyclicShiftViaLowerHeadPair₁₈₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 12. -/
def cyclicShiftViaLowerHeadF₃₂₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R')) (cyclicShiftViaLowerHeadSeg₆₄₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₈₆x R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅₀ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₃₂₂g_eq_F₃₂₂ (R R' S S' : B) : cyclicShiftViaLowerHeadF₃₂₂g R R' S S' = cyclicShiftViaLowerHeadF₃₂₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₃₂₂g cyclicShiftViaLowerHeadF₃₂₂
  rw [viaLowerHeadPair₁₈₆_eq]

theorem viaLowerHeadD₇₃₀_eq_F₃₂₂_d (R R' S S' : B) : cyclicShiftViaLowerHeadD₇₃₀ R R' S S' = cyclicShiftViaLowerHeadF₃₂₂ R R' S S' := by
  rw [viaLowerHeadD₇₃₀_eq_L₁₁₇₃, viaLowerHeadL₁₁₇₃_eq_L₁₁₇₇, viaLowerHeadL₁₁₇₇_eq_F₃₂₂g, viaLowerHeadF₃₂₂g_eq_F₃₂₂]

/-- `D₇₃₁` with `D₇₃₀` replaced by `F₃₂₂`. -/
def cyclicShiftViaLowerHeadD₇₃₄ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ (assoc S' R' S ⊗ₘ 𝟙 R) ≫ ((𝟙 S' ⊗ₘ braid R' S) ⊗ₘ 𝟙 R) ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₃₂₂ R R' S S') (assocInv (S ⊗ S') R' R) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadSeg₆₄₅ R R' S S') ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
