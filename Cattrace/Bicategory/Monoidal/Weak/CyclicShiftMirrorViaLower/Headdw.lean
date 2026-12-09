import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headdv

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 101

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 1: cancel (assocCounit S (S' ⊗ R') R).symm with step 28 (right, 2 runs)
* SL-mid in its `a•` form, backwards (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`): the two middle-slot naturalities of `a•` at `b_{R',S'}` (π) and `b_{S',R'}` (r2) and r2's kill of `ν_{S',R'}` in the slot `(S ⊗ −) ⊗ R` behind `a•_{S,S'⊗R',R}` are the kill in the slot `S ⊗ (− ⊗ R)` in front of it — r2ᵐ's
* the end junction (the frames of the two kits, a pure frame identity): the five naturality cells of `a•` whose partner in the chain is the naturality of `a` at the same letters are read as vertical mates (`assocInvNat_symm_eq_vmate_weak`)

Continued in Headdx.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- After SL-mid on r2's kill, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₉₆g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₅ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₄ R R' S S') (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₈ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₇₅ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₂₉₅_eq_F₂₉₆g (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₅ R R' S S' = cyclicShiftViaLowerHeadF₂₉₆g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₅ cyclicShiftViaLowerHeadF₂₉₆g cyclicShiftViaLowerHeadPair₁₇₄x cyclicShiftViaLowerHeadSeg₆₂₇ cyclicShiftViaLowerHeadPair₁₇₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid on r2's kill, reduction step 1. -/
def cyclicShiftViaLowerHeadF₂₉₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₅ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₄ R R' S S') (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₈ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₇₅x R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₉₆g_eq_F₂₉₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₆g R R' S S' = cyclicShiftViaLowerHeadF₂₉₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₆g cyclicShiftViaLowerHeadF₂₉₆
  rw [viaLowerHeadPair₁₇₅_eq]

theorem viaLowerHeadF₂₉₅_eq_F₂₉₆_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₅ R R' S S' = cyclicShiftViaLowerHeadF₂₉₆ R R' S S' := by
  rw [viaLowerHeadF₂₉₅_eq_F₂₉₆g, viaLowerHeadF₂₉₆g_eq_F₂₉₆]

/-- `D₆₇₆` with `F₂₉₅` replaced by `F₂₉₆`. -/
def cyclicShiftViaLowerHeadD₆₇₉ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadF₂₉₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) (assocInv S (S' ⊗ R') R) ≪≫ λ_ (assocInv S (S' ⊗ R') R)) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₇₆_eq_D₆₇₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₇₆ R R' S S' = cyclicShiftViaLowerHeadD₆₇₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₇₆ cyclicShiftViaLowerHeadD₆₇₉
  rw [viaLowerHeadF₂₉₅_eq_F₂₉₆_d]

/-- `D₆₇₇` with `D₆₇₆` replaced by `D₆₇₉`. -/
def cyclicShiftViaLowerHeadD₆₈₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₆₇₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (pentagonator S S' R' R) (assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₇₇_eq_D₆₈₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₇₇ R R' S S' = cyclicShiftViaLowerHeadD₆₈₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₇₇ cyclicShiftViaLowerHeadD₆₈₀
  rw [viaLowerHeadD₆₇₆_eq_D₆₇₉]

/-- `D₆₇₈` with `D₆₇₇` replaced by `D₆₈₀`. -/
def cyclicShiftViaLowerHeadD₆₈₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₆₈₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₆₈Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₇₈_eq_D₆₈₁ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₇₈ R R' S S' = cyclicShiftViaLowerHeadD₆₈₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₇₈ cyclicShiftViaLowerHeadD₆₈₁
  rw [viaLowerHeadD₆₇₇_eq_D₆₈₀]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₂₉ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S))) (cyclicShiftViaLowerHeadSeg₆₂₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₄ R R' S S') (assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₈ R R' S S') ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₃₀ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadPair₁₇₅x R R' S S') ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R) ≪⊗≫
    Iso.refl _

/-- `F₂₉₆` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₃₅ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₉ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₃₀ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₂₉₆_eq_L₁₁₃₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₆ R R' S S' = cyclicShiftViaLowerHeadL₁₁₃₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₆ cyclicShiftViaLowerHeadL₁₁₃₅ cyclicShiftViaLowerHeadSeg₆₂₉ cyclicShiftViaLowerHeadSeg₆₃₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₇₆ (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ((assocCounit S (S' ⊗ R') R).symm)) ≪≫ whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₇₆x (R R' S S' : B) := whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ((assocCounit S (S' ⊗ R') R).symm))

theorem viaLowerHeadPair₁₇₆_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₇₆ R R' S S' = cyclicShiftViaLowerHeadPair₁₇₆x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid on r2's kill, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₉₇g (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 S) (braid S' R') (𝟙 R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₇₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₃₀_eq_F₂₉₇g (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₃₀ R R' S S' = cyclicShiftViaLowerHeadF₂₉₇g R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₃₀ cyclicShiftViaLowerHeadF₂₉₇g cyclicShiftViaLowerHeadPair₁₇₅x cyclicShiftViaLowerHeadPair₁₇₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid on r2's kill, reduction step 1. -/
def cyclicShiftViaLowerHeadF₂₉₇ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (whiskerRightIso (assocNat (𝟙 S) (braid S' R') (𝟙 R)) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)))) ≪⊗≫
    cyclicShiftViaLowerHeadPair₁₇₆x R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₉₇g_eq_F₂₉₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₇g R R' S S' = cyclicShiftViaLowerHeadF₂₉₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₇g cyclicShiftViaLowerHeadF₂₉₇
  rw [viaLowerHeadPair₁₇₆_eq]

theorem viaLowerHeadSeg₆₃₀_eq_F₂₉₇_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₃₀ R R' S S' = cyclicShiftViaLowerHeadF₂₉₇ R R' S S' := by
  rw [viaLowerHeadSeg₆₃₀_eq_F₂₉₇g, viaLowerHeadF₂₉₇g_eq_F₂₉₇]

/-- `L₁₁₃₅` with `Seg₆₃₀` replaced by `F₂₉₇`. -/
def cyclicShiftViaLowerHeadD₆₈₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₉ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadF₂₉₇ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadL₁₁₃₅_eq_D₆₈₂ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₃₅ R R' S S' = cyclicShiftViaLowerHeadD₆₈₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₃₅ cyclicShiftViaLowerHeadD₆₈₂
  rw [viaLowerHeadSeg₆₃₀_eq_F₂₉₇_d]

theorem viaLowerHeadF₂₉₆_eq_D₆₈₂_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₆ R R' S S' = cyclicShiftViaLowerHeadD₆₈₂ R R' S S' := by
  rw [viaLowerHeadF₂₉₆_eq_L₁₁₃₅, viaLowerHeadL₁₁₃₅_eq_D₆₈₂]

/-- `D₆₇₉` with `F₂₉₆` replaced by `D₆₈₂`. -/
def cyclicShiftViaLowerHeadD₆₈₃ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₆₈₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) (assocInv S (S' ⊗ R') R) ≪≫ λ_ (assocInv S (S' ⊗ R') R)) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₇₉_eq_D₆₈₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₇₉ R R' S S' = cyclicShiftViaLowerHeadD₆₈₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₇₉ cyclicShiftViaLowerHeadD₆₈₃
  rw [viaLowerHeadF₂₉₆_eq_D₆₈₂_d]

/-- `D₆₈₀` with `D₆₇₉` replaced by `D₆₈₃`. -/
def cyclicShiftViaLowerHeadD₆₈₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₆₈₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (pentagonator S S' R' R) (assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₀_eq_D₆₈₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₀ R R' S S' = cyclicShiftViaLowerHeadD₆₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₀ cyclicShiftViaLowerHeadD₆₈₄
  rw [viaLowerHeadD₆₇₉_eq_D₆₈₃]

/-- `D₆₈₁` with `D₆₈₀` replaced by `D₆₈₄`. -/
def cyclicShiftViaLowerHeadD₆₈₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₆₈₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₆₈Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₁_eq_D₆₈₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₁ R R' S S' = cyclicShiftViaLowerHeadD₆₈₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₁ cyclicShiftViaLowerHeadD₆₈₅
  rw [viaLowerHeadD₆₈₀_eq_D₆₈₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₃₁ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R)) (assocNat (𝟙 S) (braid S' R') (𝟙 R)) ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 S') (braid R S) (𝟙 R')).symm) ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R))) ≪⊗≫
    Iso.refl _

/-- `F₂₉₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₃₆ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₃₁ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) ((assocCounit S (S' ⊗ R') R).symm) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₂₉₇_eq_L₁₁₃₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₇ R R' S S' = cyclicShiftViaLowerHeadL₁₁₃₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₇ cyclicShiftViaLowerHeadL₁₁₃₆ cyclicShiftViaLowerHeadPair₁₇₆x cyclicShiftViaLowerHeadSeg₆₃₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₆₈₂` with `F₂₉₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₃₇ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₉ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadL₁₁₃₆ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₂_eq_L₁₁₃₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₂ R R' S S' = cyclicShiftViaLowerHeadL₁₁₃₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₂ cyclicShiftViaLowerHeadL₁₁₃₇
  rw [viaLowerHeadF₂₉₇_eq_L₁₁₃₆]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₃₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₉ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₃₁ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

/-- `D₆₈₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₃₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R))) (whiskerRightIso ((assocCounit S (S' ⊗ R') R).symm) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₃₇_eq_L₁₁₃₈ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₃₇ R R' S S' = cyclicShiftViaLowerHeadL₁₁₃₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₃₇ cyclicShiftViaLowerHeadL₁₁₃₈ cyclicShiftViaLowerHeadL₁₁₃₆ cyclicShiftViaLowerHeadSeg₆₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadD₆₈₂_eq_L₁₁₃₈_cut (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₂ R R' S S' = cyclicShiftViaLowerHeadL₁₁₃₈ R R' S S' := by
  rw [viaLowerHeadD₆₈₂_eq_L₁₁₃₇, viaLowerHeadL₁₁₃₇_eq_L₁₁₃₈]

/-- `D₆₈₃` with `D₆₈₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₁₃₉ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadL₁₁₃₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) (assocInv S (S' ⊗ R') R) ≪≫ λ_ (assocInv S (S' ⊗ R') R)) (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₃_eq_L₁₁₃₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₃ R R' S S' = cyclicShiftViaLowerHeadL₁₁₃₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₃ cyclicShiftViaLowerHeadL₁₁₃₉
  rw [viaLowerHeadD₆₈₂_eq_L₁₁₃₈_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₇₇ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit S (S' ⊗ R') R).symm) ≪≫ whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₇₇x (R R' S S' : B) := whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) _ ≪≫ whiskerLeftIso _ ((assocCounit S (S' ⊗ R') R).symm)

theorem viaLowerHeadPair₁₇₇_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₇₇ R R' S S' = cyclicShiftViaLowerHeadPair₁₇₇x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid on r2's kill, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₉₈g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₇₇ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₁₃₉_eq_F₂₉₈g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₁₃₉ R R' S S' = cyclicShiftViaLowerHeadF₂₉₈g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₁₃₉ cyclicShiftViaLowerHeadF₂₉₈g cyclicShiftViaLowerHeadL₁₁₃₈ cyclicShiftViaLowerHeadPair₁₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid on r2's kill, reduction step 1. -/
def cyclicShiftViaLowerHeadF₂₉₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₇₇x R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (assocCounit S (S' ⊗ R') R) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₉₈g_eq_F₂₉₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₈g R R' S S' = cyclicShiftViaLowerHeadF₂₉₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₈g cyclicShiftViaLowerHeadF₂₉₈
  rw [viaLowerHeadPair₁₇₇_eq]

theorem viaLowerHeadD₆₈₃_eq_F₂₉₈_d (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₃ R R' S S' = cyclicShiftViaLowerHeadF₂₉₈ R R' S S' := by
  rw [viaLowerHeadD₆₈₃_eq_L₁₁₃₉, viaLowerHeadL₁₁₃₉_eq_F₂₉₈g, viaLowerHeadF₂₉₈g_eq_F₂₉₈]

/-- `D₆₈₄` with `D₆₈₃` replaced by `F₂₉₈`. -/
def cyclicShiftViaLowerHeadD₆₈₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadF₂₉₈ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (pentagonator S S' R' R) (assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₄_eq_D₆₈₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₄ R R' S S' = cyclicShiftViaLowerHeadD₆₈₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₄ cyclicShiftViaLowerHeadD₆₈₆
  rw [viaLowerHeadD₆₈₃_eq_F₂₉₈_d]

/-- `D₆₈₅` with `D₆₈₄` replaced by `D₆₈₆`. -/
def cyclicShiftViaLowerHeadD₆₈₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₆₈₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₆₈Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₅_eq_D₆₈₇ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₅ R R' S S' = cyclicShiftViaLowerHeadD₆₈₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₅ cyclicShiftViaLowerHeadD₆₈₇
  rw [viaLowerHeadD₆₈₄_eq_D₆₈₆]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₈₉ (R R' S S' : B) := ((assocCounit S (S' ⊗ R') R).symm) ≪≫ (assocCounit S (S' ⊗ R') R)

theorem viaLowerHeadPairC₈₉_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₈₉ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After SL-mid on r2's kill, reduction step 1 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₉₉g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₈₉ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₂₉₈_eq_F₂₉₉g (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₈ R R' S S' = cyclicShiftViaLowerHeadF₂₉₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₈ cyclicShiftViaLowerHeadF₂₉₉g cyclicShiftViaLowerHeadPair₁₇₇x cyclicShiftViaLowerHeadPairC₈₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid on r2's kill, reduction step 1. -/
def cyclicShiftViaLowerHeadF₂₉₉ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₉₉g_eq_F₂₉₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₉g R R' S S' = cyclicShiftViaLowerHeadF₂₉₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₉g cyclicShiftViaLowerHeadF₂₉₉
  rw [viaLowerHeadPairC₈₉_eq]

theorem viaLowerHeadF₂₉₈_eq_F₂₉₉_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₈ R R' S S' = cyclicShiftViaLowerHeadF₂₉₉ R R' S S' := by
  rw [viaLowerHeadF₂₉₈_eq_F₂₉₉g, viaLowerHeadF₂₉₉g_eq_F₂₉₉]

/-- `D₆₈₆` with `F₂₉₈` replaced by `F₂₉₉`. -/
def cyclicShiftViaLowerHeadD₆₈₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadF₂₉₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (pentagonator S S' R' R) (assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₆_eq_D₆₈₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₆ R R' S S' = cyclicShiftViaLowerHeadD₆₈₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₆ cyclicShiftViaLowerHeadD₆₈₈
  rw [viaLowerHeadF₂₉₈_eq_F₂₉₉_d]

/-- `D₆₈₇` with `D₆₈₆` replaced by `D₆₈₈`. -/
def cyclicShiftViaLowerHeadD₆₈₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₆₈₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₆₈Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₁₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₆₈₇_eq_D₆₈₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₇ R R' S S' = cyclicShiftViaLowerHeadD₆₈₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₆₈₇ cyclicShiftViaLowerHeadD₆₈₉
  rw [viaLowerHeadD₆₈₆_eq_D₆₈₈]

theorem viaLowerHead_ck_H_1 (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₈₉ R R' S S' = cyclicShiftViaLowerHeadD₆₈₉ R R' S S' := by
  rw [viaLowerHeadF₂₈₉_eq_D₆₅₉, viaLowerHeadD₆₅₉_eq_D₆₆₂, viaLowerHeadD₆₆₂_eq_D₆₆₄, viaLowerHeadD₆₆₄_eq_D₆₆₉, viaLowerHeadD₆₆₉_eq_D₆₇₂, viaLowerHeadD₆₇₂_eq_D₆₇₅, viaLowerHeadD₆₇₅_eq_D₆₇₈, viaLowerHeadD₆₇₈_eq_D₆₈₁, viaLowerHeadD₆₈₁_eq_D₆₈₅, viaLowerHeadD₆₈₅_eq_D₆₈₇, viaLowerHeadD₆₈₇_eq_D₆₈₉]

/-- `a•`'s naturality cell `assocInvNat (braid R' S) (𝟙 S') (𝟙 R)` read as the vertical mate of `a`'s. -/
def cyclicShiftViaLowerHeadN₈ (R R' S S' : B) :
    assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ S) S' R) (whiskerRightIso (vmate (assocCounit (R' ⊗ S) S' R) (assocUnit (S ⊗ R') S' R) (assocNat (braid R' S) (𝟙 S') (𝟙 R)).symm) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadPair₉₉Y R R' S S') ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R)) (assocInvNat (𝟙 S) (𝟙 S') (braid R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₂₀_eq_N₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₂₀ R R' S S' = cyclicShiftViaLowerHeadN₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₂₀ cyclicShiftViaLowerHeadN₈
  rw [assocInvNat_symm_eq_vmate_weak (braid R' S) (𝟙 S') (𝟙 R)]

/-- `Seg₆₃₂` with `Seg₆₂₀` replaced by `N₈`. -/
def cyclicShiftViaLowerHeadD₆₉₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadN₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₂₉ R R' S S') (assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₃₁ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₃₂_eq_D₆₉₀ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₃₂ R R' S S' = cyclicShiftViaLowerHeadD₆₉₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₃₂ cyclicShiftViaLowerHeadD₆₉₀
  rw [viaLowerHeadSeg₆₂₀_eq_N₈]

/-- `F₂₉₉` with `Seg₆₃₂` replaced by `D₆₉₀`. -/
def cyclicShiftViaLowerHeadD₆₉₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₆₉₀ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis S' R') R)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₉₉_eq_D₆₉₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₉₉ R R' S S' = cyclicShiftViaLowerHeadD₆₉₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₉₉ cyclicShiftViaLowerHeadD₆₉₁
  rw [viaLowerHeadSeg₆₃₂_eq_D₆₉₀]

end BraidedMonoidalBicategory
end Cattrace
