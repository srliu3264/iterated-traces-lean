import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headar

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 19

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 7: cancel whiskerLeftEquivCounit S' (assocCounit R S R') with step 180 (right, 1 runs)
* reduction step 8: cancel assocCounit S' (R ⊗ S) R' with step 179 (right, 1 runs)

Continued in Headat.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₀_eq_F₁₈g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₀ R R' S S' = cyclicShiftViaLowerHeadF₁₈g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₀ cyclicShiftViaLowerHeadF₁₈g cyclicShiftViaLowerHeadPair₁₁x cyclicShiftViaLowerHeadL₉₉ cyclicShiftViaLowerHeadPairC₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 7. -/
def cyclicShiftViaLowerHeadF₁₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₄ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R')) (cyclicShiftViaLowerHeadPair₉Y R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R'))) (assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₁₈g_eq_F₁₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₈g R R' S S' = cyclicShiftViaLowerHeadF₁₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₁₈g cyclicShiftViaLowerHeadF₁₈
  rw [viaLowerHeadPairC₇_eq]

theorem viaLowerHeadF₁₇_eq_F₁₈_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₇ R R' S S' = cyclicShiftViaLowerHeadF₁₈ R R' S S' := by
  rw [viaLowerHeadF₁₇_eq_L₁₀₀, viaLowerHeadL₁₀₀_eq_F₁₈g, viaLowerHeadF₁₈g_eq_F₁₈]

/-- `D₁₃` with `F₁₇` replaced by `F₁₈`. -/
def cyclicShiftViaLowerHeadD₁₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadF₁₈ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₃_eq_D₁₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₃ R R' S S' = cyclicShiftViaLowerHeadD₁₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₃ cyclicShiftViaLowerHeadD₁₄
  rw [viaLowerHeadF₁₇_eq_F₁₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₆ (R R' S S' : B) :
    ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R))) (whiskerRightIso ((pentVar₁Mirror S R' S' R).symm) ((𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ assocInv S R' (S' ⊗ R)) ((tensorIdLeft S R' (braid S' R)).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R)) ((assocInvNat (𝟙 S) (𝟙 R') (braid S' R)).symm) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R))) (whiskerRightIso ((whiskerLeftEquivCounit S (assocCounit R' R S')).symm) (assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R')) (whiskerRightIso ((tensorLeftIso₆₆ S (breenFramedIsoMirror S' R R')).symm) ((𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S S' R R').symm) ((𝟙 S ⊗ₘ assocInv S' R R') ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R') (whiskerRightIso ((whiskerLeftEquivUnit S (assocUnit S' R R')).symm) ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (𝟙 S) (braid S' R) (𝟙 R')).symm) ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R')) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S R S') R').symm) (assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerRightIso ((tensorRightIso₆₆ (breenFramedIsoMirror S' R S) R').symm) ((assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S')) ≪⊗≫
    whiskerLeftIso ((assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (compUnit₂ (assocUnit (S' ⊗ R) S R') (assocUnit S' R (S ⊗ R'))) (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((pentagonator S' R S R').symm) (assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S'))) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R') (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S')) ≪⊗≫
    Iso.refl _

/-- `Seg₆₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₁ (R R' S S' : B) :
    assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R') ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R R')) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (cyclicShiftViaLowerHeadSeg₆₆ R R' S S') ≪⊗≫
    whiskerRightIso (assocCounit S' (R ⊗ S) R') ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₃_eq_L₁₀₁ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₃ R R' S S' = cyclicShiftViaLowerHeadL₁₀₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₃ cyclicShiftViaLowerHeadL₁₀₁ cyclicShiftViaLowerHeadSeg₆₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₆₄` with `Seg₆₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₁ R R' S S') ((assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R)) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadM₈ R R' S S') (assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    cyclicShiftViaLowerHeadL₁₀₁ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₆₄_eq_L₁₀₂ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄ R R' S S' = cyclicShiftViaLowerHeadL₁₀₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₄ cyclicShiftViaLowerHeadL₁₀₂
  rw [viaLowerHeadSeg₆₃_eq_L₁₀₁]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₇ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₁ R R' S S') ((assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R)) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadM₈ R R' S S') (assocInv S (R' ⊗ S') R ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R))) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (cyclicShiftViaLowerHeadSeg₆₆ R R' S S') ≪⊗≫
    Iso.refl _

/-- `Seg₆₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≅
      (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₇ R R' S S' ≪⊗≫
    whiskerRightIso (assocCounit S' (R ⊗ S) R') ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc R S' S ⊗ₘ 𝟙 R') ≫ ((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ (𝟙 S ⊗ₘ assocInv R R' S') ≫ (𝟙 S ⊗ₘ (braid R R' ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R' R S') ≫ assocInv S R' (R ⊗ S')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₂_eq_L₁₀₃ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₂ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₂ cyclicShiftViaLowerHeadL₁₀₃ cyclicShiftViaLowerHeadL₁₀₁ cyclicShiftViaLowerHeadSeg₆₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₆₄_eq_L₁₀₃_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₄ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃ R R' S S' := by
  rw [viaLowerHeadSeg₆₄_eq_L₁₀₂, viaLowerHeadL₁₀₂_eq_L₁₀₃]

/-- `F₁₈` with `Seg₆₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadL₁₀₃ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R')) (cyclicShiftViaLowerHeadPair₉Y R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ assoc R S R'))) (assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₁₈_eq_L₁₀₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₈ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₁₈ cyclicShiftViaLowerHeadL₁₀₄
  rw [viaLowerHeadSeg₆₄_eq_L₁₀₃_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₂ (R R' S S' : B) := whiskerRightIso (assocCounit S' (R ⊗ S) R') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R')) (cyclicShiftViaLowerHeadPair₉Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₂x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R')) (cyclicShiftViaLowerHeadPair₉Y R R' S S')) ≪≫ whiskerRightIso (assocCounit S' (R ⊗ S) R') _

theorem viaLowerHeadPair₁₂_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₂ R R' S S' = cyclicShiftViaLowerHeadPair₁₂x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The head path against the mirror reduction, first reduction, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₁₉g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₇ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftViaLowerHeadPair₁₂ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₄_eq_F₁₉g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₄ R R' S S' = cyclicShiftViaLowerHeadF₁₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₄ cyclicShiftViaLowerHeadF₁₉g cyclicShiftViaLowerHeadL₁₀₃ cyclicShiftViaLowerHeadPair₁₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 8. -/
def cyclicShiftViaLowerHeadF₁₉ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₇ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftViaLowerHeadPair₁₂x R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₁₉g_eq_F₁₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₉g R R' S S' = cyclicShiftViaLowerHeadF₁₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₁₉g cyclicShiftViaLowerHeadF₁₉
  rw [viaLowerHeadPair₁₂_eq]

theorem viaLowerHeadF₁₈_eq_F₁₉_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₈ R R' S S' = cyclicShiftViaLowerHeadF₁₉ R R' S S' := by
  rw [viaLowerHeadF₁₈_eq_L₁₀₄, viaLowerHeadL₁₀₄_eq_F₁₉g, viaLowerHeadF₁₉g_eq_F₁₉]

/-- `D₁₄` with `F₁₈` replaced by `F₁₉`. -/
def cyclicShiftViaLowerHeadD₁₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadF₁₉ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₄_eq_D₁₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₄ R R' S S' = cyclicShiftViaLowerHeadD₁₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₄ cyclicShiftViaLowerHeadD₁₅
  rw [viaLowerHeadF₁₈_eq_F₁₉_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₆₈ (R R' S S' : B) :
    assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S' R S) R').symm) (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' R S R') (assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((compUnit₂ (assocUnit (S' ⊗ R) S R') (assocUnit S' R (S ⊗ R'))).symm) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R') (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₃₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₆₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₅ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocCounit S' (R ⊗ S) R').symm) ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R') ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₆₅_eq_L₁₀₅ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₆₅ R R' S S' = cyclicShiftViaLowerHeadL₁₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₆₅ cyclicShiftViaLowerHeadL₁₀₅ cyclicShiftViaLowerHeadSeg₆₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₁₉` with `Seg₆₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₇ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftViaLowerHeadPair₁₂x R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadL₁₀₅ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₁₉_eq_L₁₀₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₉ R R' S S' = cyclicShiftViaLowerHeadL₁₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₁₉ cyclicShiftViaLowerHeadL₁₀₆
  rw [viaLowerHeadSeg₆₅_eq_L₁₀₅]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₈ (R R' S S' : B) := (assocCounit S' (R ⊗ S) R') ≪≫ ((assocCounit S' (R ⊗ S) R').symm)

theorem viaLowerHeadPairC₈_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₈ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The head path against the mirror reduction, first reduction, reduction step 8 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₀g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₇ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R')) (cyclicShiftViaLowerHeadPair₉Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₈ R R' S S') ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₆_eq_F₂₀g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₆ R R' S S' = cyclicShiftViaLowerHeadF₂₀g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₆ cyclicShiftViaLowerHeadF₂₀g cyclicShiftViaLowerHeadPair₁₂x cyclicShiftViaLowerHeadL₁₀₅ cyclicShiftViaLowerHeadPairC₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head path against the mirror reduction, first reduction, reduction step 8. -/
def cyclicShiftViaLowerHeadF₂₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ (assocInv S R' S' ⊗ₘ 𝟙 R) ≫ assoc (S ⊗ R') S' R ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R) ≅
      (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₇ R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R')) (cyclicShiftViaLowerHeadPair₉Y R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (Iso.refl (assocInv S' (R ⊗ S) R' ≫ assoc S' (R ⊗ S) R')) ((𝟙 S' ⊗ₘ assoc R S R') ≫ assocInv S' R (S ⊗ R') ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R S R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₆₈ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₀g_eq_F₂₀ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₀g R R' S S' = cyclicShiftViaLowerHeadF₂₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₀g cyclicShiftViaLowerHeadF₂₀
  rw [viaLowerHeadPairC₈_eq]

theorem viaLowerHeadF₁₉_eq_F₂₀_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₁₉ R R' S S' = cyclicShiftViaLowerHeadF₂₀ R R' S S' := by
  rw [viaLowerHeadF₁₉_eq_L₁₀₆, viaLowerHeadL₁₀₆_eq_F₂₀g, viaLowerHeadF₂₀g_eq_F₂₀]

/-- `D₁₅` with `F₁₉` replaced by `F₂₀`. -/
def cyclicShiftViaLowerHeadD₁₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₆₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S))) (cyclicShiftViaLowerHeadF₂₀ R R' S S') ≪⊗≫
    whiskerRightIso (Iso.refl (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)))) ((𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₆₂ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇ R R' S S') ((𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₁₅_eq_D₁₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₁₅ R R' S S' = cyclicShiftViaLowerHeadD₁₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₁₅ cyclicShiftViaLowerHeadD₁₆
  rw [viaLowerHeadF₁₉_eq_F₂₀_d]

end BraidedMonoidalBicategory
end Cattrace
