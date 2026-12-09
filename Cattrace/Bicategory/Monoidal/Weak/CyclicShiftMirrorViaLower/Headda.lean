import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headcz

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 79

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 4: cancel (tensorIdLeft S S' (braid R R')).symm with step 55 (right, 3 runs)
* reduction step 5: cancel assocCounit (S ⊗ S') R' R with step 90 (right, 6 runs)

Continued in Headdb.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₀₂_eq_L₈₀₃ (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₀₂ R R' S S' = cyclicShiftViaLowerHeadL₈₀₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₀₂ cyclicShiftViaLowerHeadL₈₀₃ cyclicShiftViaLowerHeadL₈₀₁ cyclicShiftViaLowerHeadSeg₄₅₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadD₅₈₇_eq_L₈₀₃_cut (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₈₇ R R' S S' = cyclicShiftViaLowerHeadL₈₀₃ R R' S S' := by
  rw [viaLowerHeadD₅₈₇_eq_L₈₀₂, viaLowerHeadL₈₀₂_eq_L₈₀₃]

/-- `D₅₈₈` with `D₅₈₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₀₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadL₈₀₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₁₄ R R' S S') (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₅₈₈_eq_L₈₀₄ (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₈₈ R R' S S' = cyclicShiftViaLowerHeadL₈₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₅₈₈ cyclicShiftViaLowerHeadL₈₀₄
  rw [viaLowerHeadD₅₈₇_eq_L₈₀₃_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₂₀ (R R' S S' : B) := whiskerRightIso ((tensorIdLeft S S' (braid R R')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftViaLowerHeadSeg₄₁₄ R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₂₀x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (cyclicShiftViaLowerHeadSeg₄₁₄ R R' S S')) ≪≫ whiskerRightIso ((tensorIdLeft S S' (braid R R')).symm) _

theorem viaLowerHeadPair₁₂₀_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₂₀ R R' S S' = cyclicShiftViaLowerHeadPair₁₂₀x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₁₄g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₀ R R' S S') (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₀₄_eq_F₂₁₄g (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₀₄ R R' S S' = cyclicShiftViaLowerHeadF₂₁₄g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₀₄ cyclicShiftViaLowerHeadF₂₁₄g cyclicShiftViaLowerHeadL₈₀₃ cyclicShiftViaLowerHeadPair₁₂₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 4. -/
def cyclicShiftViaLowerHeadF₂₁₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₀x R R' S S') (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₁₄g_eq_F₂₁₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₄g R R' S S' = cyclicShiftViaLowerHeadF₂₁₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₄g cyclicShiftViaLowerHeadF₂₁₄
  rw [viaLowerHeadPair₁₂₀_eq]

theorem viaLowerHeadD₅₈₈_eq_F₂₁₄_d (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₈₈ R R' S S' = cyclicShiftViaLowerHeadF₂₁₄ R R' S S' := by
  rw [viaLowerHeadD₅₈₈_eq_L₈₀₄, viaLowerHeadL₈₀₄_eq_F₂₁₄g, viaLowerHeadF₂₁₄g_eq_F₂₁₄]

/-- `D₅₈₉` with `D₅₈₈` replaced by `F₂₁₄`. -/
def cyclicShiftViaLowerHeadD₅₉₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadF₂₁₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R))) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₄₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₅₈₉_eq_D₅₉₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₈₉ R R' S S' = cyclicShiftViaLowerHeadD₅₉₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₅₈₉ cyclicShiftViaLowerHeadD₅₉₀
  rw [viaLowerHeadD₅₈₈_eq_F₂₁₄_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₃ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₁₄ R R' S S') (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

/-- `F₂₁₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₀₅ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (whiskerRightIso ((tensorIdLeft S S' (braid R R')).symm) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₂₁₄_eq_L₈₀₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₄ R R' S S' = cyclicShiftViaLowerHeadL₈₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₄ cyclicShiftViaLowerHeadL₈₀₅ cyclicShiftViaLowerHeadPair₁₂₀x cyclicShiftViaLowerHeadSeg₄₅₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₅₉₀` with `F₂₁₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₀₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadL₈₀₅ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R))) ((𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₄₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₅₉₀_eq_L₈₀₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₉₀ R R' S S' = cyclicShiftViaLowerHeadL₈₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₅₉₀ cyclicShiftViaLowerHeadL₈₀₆
  rw [viaLowerHeadF₂₁₄_eq_L₈₀₅]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₂₁ (R R' S S' : B) := whiskerLeftIso _ ((tensorIdLeft S S' (braid R R')).symm) ≪≫ whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₂₁x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') _ ≪≫ whiskerLeftIso _ ((tensorIdLeft S S' (braid R R')).symm)

theorem viaLowerHeadPair₁₂₁_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₂₁ R R' S S' = cyclicShiftViaLowerHeadPair₁₂₁x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₁₅g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₁ R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₄₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₀₆_eq_F₂₁₅g (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₀₆ R R' S S' = cyclicShiftViaLowerHeadF₂₁₅g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₀₆ cyclicShiftViaLowerHeadF₂₁₅g cyclicShiftViaLowerHeadL₈₀₅ cyclicShiftViaLowerHeadPair₁₂₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 4. -/
def cyclicShiftViaLowerHeadF₂₁₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₁x R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₄₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₁₅g_eq_F₂₁₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₅g R R' S S' = cyclicShiftViaLowerHeadF₂₁₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₅g cyclicShiftViaLowerHeadF₂₁₅
  rw [viaLowerHeadPair₁₂₁_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₄ (R R' S S' : B) :
    (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≅
      (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (braidInterchange S' R S R') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R)) ≪⊗≫
    whiskerLeftIso ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (cyclicShiftViaLowerHeadSeg₂₈₄ R R' S S') ≪⊗≫
    Iso.refl _

/-- `Seg₄₄₆` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₀₇ (R R' S S' : B) :
    (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≅
      (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₄ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₄₄₆_eq_L₈₀₇ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₆ R R' S S' = cyclicShiftViaLowerHeadL₈₀₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₄₆ cyclicShiftViaLowerHeadL₈₀₇ cyclicShiftViaLowerHeadSeg₄₄₅ cyclicShiftViaLowerHeadSeg₄₅₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₄₄₇` with `Seg₄₄₆` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₀₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftViaLowerHeadL₈₀₇ R R' S S') ≪⊗≫
    cyclicShiftViaLowerHeadSeg₂₉₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₄₇_eq_L₈₀₈ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₇ R R' S S' = cyclicShiftViaLowerHeadL₈₀₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₄₇ cyclicShiftViaLowerHeadL₈₀₈
  rw [viaLowerHeadSeg₄₄₆_eq_L₈₀₇]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftViaLowerHeadSeg₄₅₄ R R' S S') ≪⊗≫
    cyclicShiftViaLowerHeadSeg₂₉₀ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₄₄₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₀₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₀₈_eq_L₈₀₉ (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₀₈ R R' S S' = cyclicShiftViaLowerHeadL₈₀₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₀₈ cyclicShiftViaLowerHeadL₈₀₉ cyclicShiftViaLowerHeadL₈₀₇ cyclicShiftViaLowerHeadSeg₄₅₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₄₄₇_eq_L₈₀₉_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₇ R R' S S' = cyclicShiftViaLowerHeadL₈₀₉ R R' S S' := by
  rw [viaLowerHeadSeg₄₄₇_eq_L₈₀₈, viaLowerHeadL₈₀₈_eq_L₈₀₉]

/-- `Seg₄₄₈` with `Seg₄₄₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₈₀₉ R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) (assocUnit S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₄₈_eq_L₈₁₀ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₈ R R' S S' = cyclicShiftViaLowerHeadL₈₁₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₄₈ cyclicShiftViaLowerHeadL₈₁₀
  rw [viaLowerHeadSeg₄₄₇_eq_L₈₀₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₅₅ R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) (assocUnit S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Seg₄₄₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₁ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≫ assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₁₀_eq_L₈₁₁ (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₁₀ R R' S S' = cyclicShiftViaLowerHeadL₈₁₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₁₀ cyclicShiftViaLowerHeadL₈₁₁ cyclicShiftViaLowerHeadL₈₀₉ cyclicShiftViaLowerHeadSeg₄₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₄₄₈_eq_L₈₁₁_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₈ R R' S S' = cyclicShiftViaLowerHeadL₈₁₁ R R' S S' := by
  rw [viaLowerHeadSeg₄₄₈_eq_L₈₁₀, viaLowerHeadL₈₁₀_eq_L₈₁₁]

/-- `Seg₄₄₉` with `Seg₄₄₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadL₈₁₁ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₄₉ R R' S S') (assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₄₉_eq_L₈₁₂ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₉ R R' S S' = cyclicShiftViaLowerHeadL₈₁₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₄₉ cyclicShiftViaLowerHeadL₈₁₂
  rw [viaLowerHeadSeg₄₄₈_eq_L₈₁₁_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₆ R R' S S' ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₄₉ R R' S S') (assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

/-- `Seg₄₄₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₃ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (tensorIdLeft S S' (braid R R')) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₁₂_eq_L₈₁₃ (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₁₂ R R' S S' = cyclicShiftViaLowerHeadL₈₁₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₁₂ cyclicShiftViaLowerHeadL₈₁₃ cyclicShiftViaLowerHeadL₈₁₁ cyclicShiftViaLowerHeadSeg₄₅₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₄₄₉_eq_L₈₁₃_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₄₉ R R' S S' = cyclicShiftViaLowerHeadL₈₁₃ R R' S S' := by
  rw [viaLowerHeadSeg₄₄₉_eq_L₈₁₂, viaLowerHeadL₈₁₂_eq_L₈₁₃]

/-- `F₂₁₅` with `Seg₄₄₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₁x R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadL₈₁₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₁₅_eq_L₈₁₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₅ R R' S S' = cyclicShiftViaLowerHeadL₈₁₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₅ cyclicShiftViaLowerHeadL₈₁₄
  rw [viaLowerHeadSeg₄₄₉_eq_L₈₁₃_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₆₈ (R R' S S' : B) := ((tensorIdLeft S S' (braid R R')).symm) ≪≫ (tensorIdLeft S S' (braid R R'))

theorem viaLowerHeadPairC₆₈_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₆₈ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 4 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₁₆g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₆₈ R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₇ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₁₄_eq_F₂₁₆g (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₁₄ R R' S S' = cyclicShiftViaLowerHeadF₂₁₆g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₁₄ cyclicShiftViaLowerHeadF₂₁₆g cyclicShiftViaLowerHeadPair₁₂₁x cyclicShiftViaLowerHeadL₈₁₃ cyclicShiftViaLowerHeadPairC₆₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 4. -/
def cyclicShiftViaLowerHeadF₂₁₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₁₆g_eq_F₂₁₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₆g R R' S S' = cyclicShiftViaLowerHeadF₂₁₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₆g cyclicShiftViaLowerHeadF₂₁₆
  rw [viaLowerHeadPairC₆₈_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₈ (R R' S S' : B) :
    (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≅
      assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R) (whiskerLeftEquivUnit S (assocUnit S' R' R)) ≪⊗≫
    whiskerRightIso (pentagonator S S' R' R) ((𝟙 S ⊗ₘ assocInv S' R' R)) ≪⊗≫
    Iso.refl _

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₅₉ (R R' S S' : B) :
    assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((pentVar₁ S' S R R').symm) ((𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') ((braidInterchange S' R S R').symm) ≪⊗≫
    Iso.refl _

/-- `Seg₄₃₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₅ (R R' S S' : B) :
    assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≅
      (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (cyclicShiftViaLowerHeadSeg₄₅₈ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) (whiskerRightIso (assocCounit (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R))) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₅₉ R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₄₃₃_eq_L₈₁₅ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₃₃ R R' S S' = cyclicShiftViaLowerHeadL₈₁₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₃₃ cyclicShiftViaLowerHeadL₈₁₅ pentVar₂ varTgtLast varSrcFirst cyclicShiftViaLowerHeadSeg₄₅₈ cyclicShiftViaLowerHeadSeg₄₅₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₄₅₀` with `Seg₄₃₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₆ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid S' S) R' R).symm (assocInv (S ⊗ S') R' R) ≪≫ assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadL₈₁₅ R R' S S') ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (braid S' S) (𝟙 R) (𝟙 R') ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R R') (tensorIdRight (braid S' S) R R')).symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₅₀_eq_L₈₁₆ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₅₀ R R' S S' = cyclicShiftViaLowerHeadL₈₁₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₅₀ cyclicShiftViaLowerHeadL₈₁₆
  rw [viaLowerHeadSeg₄₃₃_eq_L₈₁₅]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerHeadPair₁₂₂Y (R R' S S' : B) :
    assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₉ R R' S S' ≪⊗≫
    whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocNat (braid S' S) (𝟙 R) (𝟙 R') ≪≫ whiskerLeftIso (assoc (S' ⊗ S) R R') (tensorIdRight (braid S' S) R R')).symm) ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₂₂ (R R' S S' : B) := whiskerLeftIso _ (assocCounit (S ⊗ S') R' R) ≪≫ whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₂Y R R' S S') _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₂₂x (R R' S S' : B) := whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₂Y R R' S S') _ ≪≫ whiskerLeftIso _ (assocCounit (S ⊗ S') R' R)

theorem viaLowerHeadPair₁₂₂_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₂₂ R R' S S' = cyclicShiftViaLowerHeadPair₁₂₂x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 5 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₁₇g (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid S' S) R' R).symm (assocInv (S ⊗ S') R' R) ≪≫ assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₅₈ R R' S S') ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₂ R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₁₆_eq_F₂₁₇g (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₁₆ R R' S S' = cyclicShiftViaLowerHeadF₂₁₇g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₁₆ cyclicShiftViaLowerHeadF₂₁₇g cyclicShiftViaLowerHeadL₈₁₅ cyclicShiftViaLowerHeadPair₁₂₂ cyclicShiftViaLowerHeadPair₁₂₂Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-mid at `(S, ν_{S',R}, R')`, reduction step 5. -/
def cyclicShiftViaLowerHeadF₂₁₇ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid S' S) R' R).symm (assocInv (S ⊗ S') R' R) ≪≫ assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₅₈ R R' S S') ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₂x R R' S S') (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₁₇g_eq_F₂₁₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₇g R R' S S' = cyclicShiftViaLowerHeadF₂₁₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₇g cyclicShiftViaLowerHeadF₂₁₇
  rw [viaLowerHeadPair₁₂₂_eq]

theorem viaLowerHeadSeg₄₅₀_eq_F₂₁₇_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₅₀ R R' S S' = cyclicShiftViaLowerHeadF₂₁₇ R R' S S' := by
  rw [viaLowerHeadSeg₄₅₀_eq_L₈₁₆, viaLowerHeadL₈₁₆_eq_F₂₁₇g, viaLowerHeadF₂₁₇g_eq_F₂₁₇]

/-- `Seg₄₅₁` with `Seg₄₅₀` replaced by `F₂₁₇`. -/
def cyclicShiftViaLowerHeadD₅₉₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₃₆₀ R R' S S') (assoc S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (cyclicShiftViaLowerHeadF₂₁₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₅₁_eq_D₅₉₁ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₅₁ R R' S S' = cyclicShiftViaLowerHeadD₅₉₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₅₁ cyclicShiftViaLowerHeadD₅₉₁
  rw [viaLowerHeadSeg₄₅₀_eq_F₂₁₇_d]

/-- `Seg₄₅₂` with `Seg₄₅₁` replaced by `D₅₉₁`. -/
def cyclicShiftViaLowerHeadD₅₉₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₃₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadD₅₉₁ R R' S S') (assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₅₂_eq_D₅₉₂ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₅₂ R R' S S' = cyclicShiftViaLowerHeadD₅₉₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₅₂ cyclicShiftViaLowerHeadD₅₉₂
  rw [viaLowerHeadSeg₄₅₁_eq_D₅₉₁]

/-- `Seg₄₅₃` with `Seg₄₅₂` replaced by `D₅₉₂`. -/
def cyclicShiftViaLowerHeadD₅₉₃ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadD₅₉₂ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₁₄ R R' S S') (assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₄₅₃_eq_D₅₉₃ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₄₅₃ R R' S S' = cyclicShiftViaLowerHeadD₅₉₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₄₅₃ cyclicShiftViaLowerHeadD₅₉₃
  rw [viaLowerHeadSeg₄₅₂_eq_D₅₉₂]

/-- `F₂₁₆` with `Seg₄₅₃` replaced by `D₅₉₃`. -/
def cyclicShiftViaLowerHeadD₅₉₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadD₅₉₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₁₈Y R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R') ≫ assocInv R (S' ⊗ S) R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) (whiskerRightIso (Iso.refl ((𝟙 (S ⊗ S') ⊗ₘ braid R R'))) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₅₇ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₁₆_eq_D₅₉₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₆ R R' S S' = cyclicShiftViaLowerHeadD₅₉₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₆ cyclicShiftViaLowerHeadD₅₉₄
  rw [viaLowerHeadSeg₄₅₃_eq_D₅₉₃]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₆₀ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (whiskerRightIso ((whiskerRightIso (tensorIdRight (braid S' S) R' R).symm (assocInv (S ⊗ S') R' R) ≪≫ assocInvNat (braid S' S) (𝟙 R') (𝟙 R)).symm) ((assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R)) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₃₂ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₅₈ R R' S S') ((𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₂₂Y R R' S S') (assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

/-- `F₂₁₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₇ (R R' S S' : B) :
    assoc S' (R ⊗ S) R' ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ assocInv (S' ⊗ S) R' R ≫ ((braid S' S ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ (assoc S S' R' ⊗ₘ 𝟙 R) ≫ ((𝟙 S ⊗ₘ braid S' R') ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₆₀ R R' S S' ≪⊗≫
    whiskerLeftIso (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₂₁₇_eq_L₈₁₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₁₇ R R' S S' = cyclicShiftViaLowerHeadL₈₁₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₁₇ cyclicShiftViaLowerHeadL₈₁₇ cyclicShiftViaLowerHeadPair₁₂₂x cyclicShiftViaLowerHeadSeg₄₆₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₅₉₁` with `F₂₁₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₈ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₃₆₀ R R' S S') (assoc S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (cyclicShiftViaLowerHeadL₈₁₇ R R' S S') ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₅₉₁_eq_L₈₁₈ (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₉₁ R R' S S' = cyclicShiftViaLowerHeadL₈₁₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₅₉₁ cyclicShiftViaLowerHeadL₈₁₈
  rw [viaLowerHeadF₂₁₇_eq_L₈₁₇]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₆₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₃₆₀ R R' S S') (assoc S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (cyclicShiftViaLowerHeadSeg₄₆₀ R R' S S') ≪⊗≫
    Iso.refl _

/-- `D₅₉₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₁₉ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₄₆₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) (whiskerRightIso (assocCounit (S ⊗ S') R' R) (assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₈₁₈_eq_L₈₁₉ (R R' S S' : B) : cyclicShiftViaLowerHeadL₈₁₈ R R' S S' = cyclicShiftViaLowerHeadL₈₁₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₈₁₈ cyclicShiftViaLowerHeadL₈₁₉ cyclicShiftViaLowerHeadL₈₁₇ cyclicShiftViaLowerHeadSeg₄₆₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadD₅₉₁_eq_L₈₁₉_cut (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₉₁ R R' S S' = cyclicShiftViaLowerHeadL₈₁₉ R R' S S' := by
  rw [viaLowerHeadD₅₉₁_eq_L₈₁₈, viaLowerHeadL₈₁₈_eq_L₈₁₉]

/-- `D₅₉₂` with `D₅₉₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₈₂₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₃₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₈₁₉ R R' S S') (assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₅₉₂_eq_L₈₂₀ (R R' S S' : B) : cyclicShiftViaLowerHeadD₅₉₂ R R' S S' = cyclicShiftViaLowerHeadL₈₂₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₅₉₂ cyclicShiftViaLowerHeadL₈₂₀
  rw [viaLowerHeadD₅₉₁_eq_L₈₁₉_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₄₆₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ (𝟙 S ⊗ₘ (braid S' R' ⊗ₘ 𝟙 R)) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R)) (cyclicShiftViaLowerHeadSeg₃₆₁ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₄₆₁ R R' S S') (assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
