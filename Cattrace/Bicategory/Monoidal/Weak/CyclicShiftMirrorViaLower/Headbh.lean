import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headbg

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 34

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 30: slide assocUnit (S ⊗ R') S' R after, then cancel; cancel (assocCounit (S ⊗ R') S' R).symm with step 64 (right, 1 runs)

Continued in Headbi.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₇₅_eq_F₇₇g (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₅ R R' S S' = cyclicShiftViaLowerHeadF₇₇g R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₅ cyclicShiftViaLowerHeadF₇₇g pentVar₁Mirror varSrcLast varTgtFirst pentRev fullMate compUnit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 30. -/
def cyclicShiftViaLowerHeadF₇₇ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R))) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso (λ_ (assoc (S ⊗ R') S' R) ≪≫ (ρ_ (assoc (S ⊗ R') S' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ R') S' R) ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (α_ (assoc (S ⊗ R') S' R) (assocInv (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)).symm) ((𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (whiskerRightIso (assocUnit S R' (S' ⊗ R)) (assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) (whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) ((𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ assocInv S R' (S' ⊗ R)) ((tensorIdLeft S R' (braid S' R)).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) ((assocInvNat (𝟙 S) (𝟙 R') (braid S' R)).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R))) (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' R S')).symm) (assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R')) (whiskerRightIso ((tensorLeftIso₆₆ S (breenFramedIsoMirror S' R R')).symm) ((𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S S' R R').symm) ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R') (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R R')).symm) ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S) (braid S' R) (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R S') R').symm) (assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirror S' R S) R').symm) ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S')) ≪⊗≫
    whiskerLeftIso ((assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit (S' ⊗ R) S R') (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₇₇g_eq_F₇₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₇₇g R R' S S' = cyclicShiftViaLowerHeadF₇₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₇₇g cyclicShiftViaLowerHeadF₇₇
  rw [show whiskerRightIso (assocUnit (S ⊗ R') S' R) (assoc (S ⊗ R') S' R) = λ_ (assoc (S ⊗ R') S' R) ≪≫ (ρ_ (assoc (S ⊗ R') S' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ R') S' R) ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (α_ (assoc (S ⊗ R') S' R) (assocInv (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit (S ⊗ R') S' R) (assocCounit (S ⊗ R') S' R) (assocUnit_assocCounit_left (S ⊗ R') S' R)]

theorem viaLowerHeadSeg₇₅_eq_F₇₇_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₅ R R' S S' = cyclicShiftViaLowerHeadF₇₇ R R' S S' := by
  rw [viaLowerHeadSeg₇₅_eq_F₇₇g, viaLowerHeadF₇₇g_eq_F₇₇]

/-- `Seg₇₆` with `Seg₇₅` replaced by `F₇₇`. -/
def cyclicShiftViaLowerHeadD₁₈₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₁ R R' S S') ((assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R)) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadM₈ R R' S S') (assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (cyclicShiftViaLowerHeadF₇₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₇₆_eq_D₁₈₄ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆ R R' S S' = cyclicShiftViaLowerHeadD₁₈₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₆ cyclicShiftViaLowerHeadD₁₈₄
  rw [viaLowerHeadSeg₇₅_eq_F₇₇_d]

/-- `D₁₄₅` with `Seg₇₆` replaced by `D₁₈₄`. -/
def cyclicShiftViaLowerHeadD₁₈₅ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadD₁₈₄ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (cyclicShiftViaLowerHeadD₁₄₄ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (𝟙 _)) (assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₇ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₄₅_eq_D₁₈₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₄₅ R R' S S' = cyclicShiftViaLowerHeadD₁₈₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₄₅ cyclicShiftViaLowerHeadD₁₈₅
  rw [viaLowerHeadSeg₇₆_eq_D₁₈₄]

/-- `D₁₈₃` with `D₁₄₅` replaced by `D₁₈₅`. -/
def cyclicShiftViaLowerHeadD₁₈₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₁₈₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadD₁₈₅ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₁₅₁ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₈₃_eq_D₁₈₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₈₃ R R' S S' = cyclicShiftViaLowerHeadD₁₈₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₈₃ cyclicShiftViaLowerHeadD₁₈₆
  rw [viaLowerHeadD₁₄₅_eq_D₁₈₅]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₃₇ (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≅
      assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (λ_ (assoc (S ⊗ R') S' R) ≪≫ (ρ_ (assoc (S ⊗ R') S' R)).symm ≪≫ whiskerLeftIso (assoc (S ⊗ R') S' R) ((assocCounit (S ⊗ R') S' R).symm) ≪≫ (α_ (assoc (S ⊗ R') S' R) (assocInv (S ⊗ R') S' R) (assoc (S ⊗ R') S' R)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (whiskerRightIso (assocUnit S R' (S' ⊗ R)) (assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R)) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₃₈ (R R' S S' : B) :
    assocInv S R' (S' ⊗ R) ≫ assocInv (S ⊗ R') S' R ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R)) (whiskerRightIso (assocCounit (S ⊗ R') S' R) ((𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (assocInv S R' (S' ⊗ R)) ((tensorIdLeft S R' (braid S' R)).symm) ≪⊗≫
    (assocInvNat (𝟙 S) (𝟙 R') (braid S' R)).symm ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R))) (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' R S')).symm) (assocInv S R' (R ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₃₉ (R R' S S' : B) :
    assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≅
      (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R')) ((tensorLeftIso₆₆ S (breenFramedIsoMirror S' R R')).symm) ≪⊗≫
    whiskerRightIso ((pentagonator S S' R R').symm) ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S'))) ≪⊗≫
    whiskerLeftIso ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R') (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R R')).symm) ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    whiskerLeftIso ((assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S) (braid S' R) (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')))) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₁₄₀ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≅
      (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R')) ((whiskerRightEquivCounit (assocCounit S R S') R').symm) ≪⊗≫
    whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirror S' R S) R').symm) ((assoc S R S' ⊗ₘ 𝟙 R')) ≪⊗≫
    whiskerLeftIso ((assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit (S' ⊗ R) S R') (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R'))) ≪⊗≫
    Iso.refl _

/-- `F₇₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₂₂₅ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R))) (whiskerRightIso (whiskerLeftEquivUnit S (assocUnit R' S' R)) (assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₇ R R' S S') ((𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) (cyclicShiftViaLowerHeadSeg₁₃₈ R R' S S') ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₃₉ R R' S S') ((𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₁₄₀ R R' S S') (assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₇₇_eq_L₂₂₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₇₇ R R' S S' = cyclicShiftViaLowerHeadL₂₂₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₇₇ cyclicShiftViaLowerHeadL₂₂₅ cyclicShiftViaLowerHeadSeg₁₃₇ cyclicShiftViaLowerHeadSeg₁₃₈ cyclicShiftViaLowerHeadSeg₁₃₉ cyclicShiftViaLowerHeadSeg₁₄₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerHeadPair₄₄Y (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≅
      assocInv S R' (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R) (assocUnit S R' (S' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R)) (whiskerRightIso ((pentagonator S R' S' R).symm) (assocInv S R' (S' ⊗ R))) ≪⊗≫
    whiskerRightIso (compCounit₂ (whiskerRightEquivCounit (assocCounit S R' S') R) (compCounit₂ (assocCounit S (R' ⊗ S') R) (whiskerLeftEquivCounit S (assocCounit R' S' R)))) (assocInv S R' (S' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₄₄ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit (S ⊗ R') S' R).symm) ≪≫ whiskerRightIso (cyclicShiftViaLowerHeadPair₄₄Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₄₄x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerHeadPair₄₄Y R R' S S') _ ≪≫ whiskerLeftIso _ ((assocCounit (S ⊗ R') S' R).symm)

theorem viaLowerHeadPair₄₄_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₄₄ R R' S S' = cyclicShiftViaLowerHeadPair₄₄x R R' S S' :=
  whiskerIso_exchange_left_right _ _

end BraidedMonoidalBicategory
end Cattrace
