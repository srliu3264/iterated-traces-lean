import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headdo

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 94

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 2: cancel (assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm with step 44 (right, 1 runs)
* reduction step 3: cancel assocUnit (S' ⊗ R) S R' with step 55 (right, 1 runs)

Continued in Headdq.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Seg₅₆₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso ((assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₂₉_eq_L₁₀₃₀ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₂₉ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₂₉ cyclicShiftViaLowerHeadL₁₀₃₀ cyclicShiftViaLowerHeadL₁₀₂₈ cyclicShiftViaLowerHeadSeg₅₇₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₅₆₇_eq_L₁₀₃₀_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₆₇ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₀ R R' S S' := by
  rw [viaLowerHeadSeg₅₆₇_eq_L₁₀₂₉, viaLowerHeadL₁₀₂₉_eq_L₁₀₃₀]

/-- `F₂₆₇` with `Seg₅₆₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₁ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadL₁₀₃₀ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl ((braid S' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')))) (assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₆₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₆₇_eq_L₁₀₃₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₆₇ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₆₇ cyclicShiftViaLowerHeadL₁₀₃₁
  rw [viaLowerHeadSeg₅₆₇_eq_L₁₀₃₀_cut]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₅₆ (R R' S S' : B) := whiskerRightIso ((assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₅₆x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S')) ≪≫ whiskerRightIso ((assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm) _

theorem viaLowerHeadPair₁₅₆_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₅₆ R R' S S' = cyclicShiftViaLowerHeadPair₁₅₆x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₆₈g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₆ R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₆₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₃₁_eq_F₂₆₈g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₃₁ R R' S S' = cyclicShiftViaLowerHeadF₂₆₈g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₃₁ cyclicShiftViaLowerHeadF₂₆₈g cyclicShiftViaLowerHeadL₁₀₃₀ cyclicShiftViaLowerHeadPair₁₅₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 2. -/
def cyclicShiftViaLowerHeadF₂₆₈ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₆x R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₆₉ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₆₈g_eq_F₂₆₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₆₈g R R' S S' = cyclicShiftViaLowerHeadF₂₆₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₆₈g cyclicShiftViaLowerHeadF₂₆₈
  rw [viaLowerHeadPair₁₅₆_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R) S) R') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₆₅ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₅₆₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ (braid S' R ⊗ₘ (𝟙 S ⊗ₘ 𝟙 R')) ≫ assocInv (R ⊗ S') S R' ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (assocInvNat (braid S' R) (𝟙 S) (𝟙 R')) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₅₆₉_eq_L₁₀₃₂ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₆₉ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₆₉ cyclicShiftViaLowerHeadL₁₀₃₂ cyclicShiftViaLowerHeadSeg₅₇₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₂₆₈` with `Seg₅₆₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₆x R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadL₁₀₃₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₆₈_eq_L₁₀₃₃ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₆₈ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₆₈ cyclicShiftViaLowerHeadL₁₀₃₃
  rw [viaLowerHeadSeg₅₆₉_eq_L₁₀₃₂]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₈₂ (R R' S S' : B) := ((assocInvNat (braid S' R) (𝟙 S) (𝟙 R')).symm) ≪≫ (assocInvNat (braid S' R) (𝟙 S) (𝟙 R'))

theorem viaLowerHeadPairC₈₂_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₈₂ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 2 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₆₉g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerHeadPairC₈₂ R R' S S') (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₂ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₃₃_eq_F₂₆₉g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₃₃ R R' S S' = cyclicShiftViaLowerHeadF₂₆₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₃₃ cyclicShiftViaLowerHeadF₂₆₉g cyclicShiftViaLowerHeadPair₁₅₆x cyclicShiftViaLowerHeadL₁₀₃₂ cyclicShiftViaLowerHeadPairC₈₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 2. -/
def cyclicShiftViaLowerHeadF₂₆₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₆₉g_eq_F₂₆₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₆₉g R R' S S' = cyclicShiftViaLowerHeadF₂₆₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₆₉g cyclicShiftViaLowerHeadF₂₆₉
  rw [viaLowerHeadPairC₈₂_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₃ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₁₆ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₅₆ R R' S S') (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₄ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') ≅
      (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₃ R R' S S' ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit (S' ⊗ R) S R') (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₅₇₁_eq_L₁₀₃₄ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₁ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₇₁ cyclicShiftViaLowerHeadL₁₀₃₄ cyclicShiftViaLowerHeadSeg₅₇₀ cyclicShiftViaLowerHeadSeg₅₇₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `F₂₆₉` with `Seg₅₇₁` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadL₁₀₃₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₆₉_eq_L₁₀₃₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₆₉ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₆₉ cyclicShiftViaLowerHeadL₁₀₃₅
  rw [viaLowerHeadSeg₅₇₁_eq_L₁₀₃₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₄ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftViaLowerHeadSeg₇₇ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadM₂₃ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₂₂₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadSeg₂₂₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₄ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₂₂₉_eq_L₁₀₃₆ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₂₂₉ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₂₂₉ cyclicShiftViaLowerHeadL₁₀₃₆ cyclicShiftViaLowerHeadSeg₂₂₅ cyclicShiftViaLowerHeadSeg₅₇₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₅₆₄` with `Seg₂₂₉` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R')) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 S) (braid R R') ≪≫ whiskerLeftIso (assocInv S' S (R ⊗ R')) (tensorIdLeft S' S (braid R R'))) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R')) ((braidInterchange S' R S R').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₀₃₆ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₅₆₄_eq_L₁₀₃₇ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₆₄ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₆₄ cyclicShiftViaLowerHeadL₁₀₃₇
  rw [viaLowerHeadSeg₂₂₉_eq_L₁₀₃₆]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₅ (R R' S S' : B) :
    (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R')) (whiskerRightIso (assocInvNat (𝟙 S') (𝟙 S) (braid R R') ≪≫ whiskerLeftIso (assocInv S' S (R ⊗ R')) (tensorIdLeft S' S (braid R R'))) ((braid S' S ⊗ₘ 𝟙 (R' ⊗ R)))) ≪⊗≫
    whiskerLeftIso ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ assocInv S' S (R ⊗ R')) ((braidInterchange S' R S R').symm) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₂₂₄ R R' S S') ((𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

/-- `Seg₅₆₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadSeg₅₇₅ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₄ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₃₇_eq_L₁₀₃₈ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₃₇ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₃₇ cyclicShiftViaLowerHeadL₁₀₃₈ cyclicShiftViaLowerHeadL₁₀₃₆ cyclicShiftViaLowerHeadSeg₅₇₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₅₆₄_eq_L₁₀₃₈_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₆₄ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₈ R R' S S' := by
  rw [viaLowerHeadSeg₅₆₄_eq_L₁₀₃₇, viaLowerHeadL₁₀₃₇_eq_L₁₀₃₈]

/-- `Seg₅₆₅` with `Seg₅₆₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₃₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₀₃₈ R R' S S') (assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadF₂₂₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₅₆₅_eq_L₁₀₃₉ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₆₅ R R' S S' = cyclicShiftViaLowerHeadL₁₀₃₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₆₅ cyclicShiftViaLowerHeadL₁₀₃₉
  rw [viaLowerHeadSeg₅₆₄_eq_L₁₀₃₈_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₄ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadF₂₂₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₅₆₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₅ R R' S S') (assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₃₉_eq_L₁₀₄₀ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₃₉ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₃₉ cyclicShiftViaLowerHeadL₁₀₄₀ cyclicShiftViaLowerHeadL₁₀₃₈ cyclicShiftViaLowerHeadSeg₅₇₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₅₆₅_eq_L₁₀₄₀_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₆₅ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₀ R R' S S' := by
  rw [viaLowerHeadSeg₅₆₅_eq_L₁₀₃₉, viaLowerHeadL₁₀₃₉_eq_L₁₀₄₀]

/-- `Seg₅₇₂` with `Seg₅₆₅` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₁ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R) S) R') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadL₁₀₄₀ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₅₇₂_eq_L₁₀₄₁ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₂ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₇₂ cyclicShiftViaLowerHeadL₁₀₄₁
  rw [viaLowerHeadSeg₅₆₅_eq_L₁₀₄₀_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₇ (R R' S S' : B) :
    ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≅
      (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R) S) R') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (cyclicShiftViaLowerHeadSeg₅₇₅ R R' S S') ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₂ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R') (whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₇ R R' S S') (assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₄₁_eq_L₁₀₄₂ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₄₁ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₄₁ cyclicShiftViaLowerHeadL₁₀₄₂ cyclicShiftViaLowerHeadL₁₀₄₀ cyclicShiftViaLowerHeadSeg₅₇₇
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₅₇₂_eq_L₁₀₄₂_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₂ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₂ R R' S S' := by
  rw [viaLowerHeadSeg₅₇₂_eq_L₁₀₄₁, viaLowerHeadL₁₀₄₁_eq_L₁₀₄₂]

/-- `F₂₆₉` with `Seg₅₇₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadL₁₀₃₄ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R') (whiskerRightIso (Iso.refl (assocInv (S' ⊗ R) S R' ≫ ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ assoc S' S (R ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadL₁₀₄₂ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadL₁₀₃₅_eq_L₁₀₄₃ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₃₅ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₃₅ cyclicShiftViaLowerHeadL₁₀₄₃
  rw [viaLowerHeadSeg₅₇₂_eq_L₁₀₄₂_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerHeadPair₁₅₇Y (R R' S S' : B) :
    ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ ((𝟙 S' ⊗ₘ 𝟙 S) ⊗ₘ braid R R') ≫ (braid S' S ⊗ₘ 𝟙 (R' ⊗ R)) ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ assoc S S' (R' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv S' R' R) ≫ assocInv S (S' ⊗ R') R ≫ assoc S (S' ⊗ R') R ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ assocInv S S' (R' ⊗ R) ≅
      (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ ((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (cyclicShiftViaLowerHeadPair₁₅₅Y R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₇ R R' S S') (assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R) ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₁₅₇ (R R' S S' : B) := whiskerRightIso (assocUnit (S' ⊗ R) S R') _ ≪≫ whiskerLeftIso _ (cyclicShiftViaLowerHeadPair₁₅₇Y R R' S S')

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₁₅₇x (R R' S S' : B) := whiskerLeftIso _ (cyclicShiftViaLowerHeadPair₁₅₇Y R R' S S') ≪≫ whiskerRightIso (assocUnit (S' ⊗ R) S R') _

theorem viaLowerHeadPair₁₅₇_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₁₅₇ R R' S S' = cyclicShiftViaLowerHeadPair₁₅₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₇₀g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₇ R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₆ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₄₃_eq_F₂₇₀g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₄₃ R R' S S' = cyclicShiftViaLowerHeadF₂₇₀g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₄₃ cyclicShiftViaLowerHeadF₂₇₀g cyclicShiftViaLowerHeadL₁₀₃₄ cyclicShiftViaLowerHeadL₁₀₄₂ cyclicShiftViaLowerHeadPair₁₅₇ cyclicShiftViaLowerHeadPair₁₅₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 3. -/
def cyclicShiftViaLowerHeadF₂₇₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₇x R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₆ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₇₀g_eq_F₂₇₀ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₇₀g R R' S S' = cyclicShiftViaLowerHeadF₂₇₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₇₀g cyclicShiftViaLowerHeadF₂₇₀
  rw [viaLowerHeadPair₁₅₇_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₈ (R R' S S' : B) :
    assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R S) R') (((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₃₉ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₇₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₄ (R R' S S' : B) :
    assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit (S' ⊗ R) S R').symm) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₈ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₇₇_eq_L₁₀₄₄ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₇ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₇ cyclicShiftViaLowerHeadL₁₀₄₄ cyclicShiftViaLowerHeadSeg₅₇₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₅₇₄` with `Seg₇₇` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftViaLowerHeadL₁₀₄₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadM₂₃ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₅₇₄_eq_L₁₀₄₅ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₄ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₇₄ cyclicShiftViaLowerHeadL₁₀₄₅
  rw [viaLowerHeadSeg₇₇_eq_L₁₀₄₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₇₉ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R')) (cyclicShiftViaLowerHeadSeg₅₇₈ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadM₂₃ R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≅
      assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit (S' ⊗ R) S R').symm) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R')) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₇₉ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₄₅_eq_L₁₀₄₆ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₄₅ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₄₅ cyclicShiftViaLowerHeadL₁₀₄₆ cyclicShiftViaLowerHeadL₁₀₄₄ cyclicShiftViaLowerHeadSeg₅₇₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₅₇₄_eq_L₁₀₄₆_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₄ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₆ R R' S S' := by
  rw [viaLowerHeadSeg₅₇₄_eq_L₁₀₄₅, viaLowerHeadL₁₀₄₅_eq_L₁₀₄₆]

/-- `Seg₅₇₆` with `Seg₅₇₄` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₀₄₆ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadF₂₂₃ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₅₇₆_eq_L₁₀₄₇ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₆ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₅₇₆ cyclicShiftViaLowerHeadL₁₀₄₇
  rw [viaLowerHeadSeg₅₇₄_eq_L₁₀₄₆_cut]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₅₈₀ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₅₇₉ R R' S S') ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R)) ≪⊗≫
    cyclicShiftViaLowerHeadF₂₂₃ R R' S S' ≪⊗≫
    Iso.refl _

/-- `Seg₅₇₆` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ R) S R' ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso ((assocUnit (S' ⊗ R) S R').symm) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₈₀ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₀₄₇_eq_L₁₀₄₈ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₀₄₇ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₀₄₇ cyclicShiftViaLowerHeadL₁₀₄₈ cyclicShiftViaLowerHeadL₁₀₄₆ cyclicShiftViaLowerHeadSeg₅₈₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₅₇₆_eq_L₁₀₄₈_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₅₇₆ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₈ R R' S S' := by
  rw [viaLowerHeadSeg₅₇₆_eq_L₁₀₄₇, viaLowerHeadL₁₀₄₇_eq_L₁₀₄₈]

/-- `F₂₇₀` with `Seg₅₇₆` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₀₄₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₇x R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadL₁₀₄₈ R R' S S' ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₂₇₀_eq_L₁₀₄₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₂₇₀ R R' S S' = cyclicShiftViaLowerHeadL₁₀₄₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₂₇₀ cyclicShiftViaLowerHeadL₁₀₄₉
  rw [viaLowerHeadSeg₅₇₆_eq_L₁₀₄₈_cut]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₈₃ (R R' S S' : B) := (assocUnit (S' ⊗ R) S R') ≪≫ ((assocUnit (S' ⊗ R) S R').symm)

theorem viaLowerHeadPairC₈₃_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₈₃ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- After SL-R on ρ's kill of `ν_{S',R}`, reduction step 3 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₂₇₁g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₅₇₃ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPair₁₅₇Y R R' S S') (((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid R' S)) ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ assocInv S' (R ⊗ S) R' ≫ (assocInv S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₈₃ R R' S S') ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')) ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R R') ≫ assocInv (S ⊗ S') R' R ≫ assoc (S ⊗ S') R' R ≫ ((𝟙 S ⊗ₘ 𝟙 S') ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadSeg₅₈₀ R R' S S' ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
