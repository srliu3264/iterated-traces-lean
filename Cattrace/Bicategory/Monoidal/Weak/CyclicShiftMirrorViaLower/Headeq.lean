import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headep

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 121

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* reduction step 47: slide (assocUnit S' R (R' ⊗ S)).symm after, then cancel; cancel pentagonator S' R R' S with step 7 (right, 1 runs)
* reduction step 48: cancel (whiskerRightEquivCounit (assocCounit S' R R') S).symm with step 7 (right, 1 runs)
* reduction step 49: slide assocUnit S' R (R' ⊗ S) after, then cancel; cancel (assocCounit S' R (R' ⊗ S)).symm with step 4 (right, 1 runs)
* reduction step 50: slide (whiskerLeftEquivCounit S' (assocCounit R R' S)).symm after, then cancel; cancel assocCounit S' (R ⊗ R') S with step 2 (right, 1 runs)
* reduction step 51: cancel whiskerLeftEquivUnit S' (assocUnit R R' S) with step 1 (right, 0 runs)
* the end junction (the frames of the two kits, a pure frame identity): the five naturality cells of `a•` whose partner in the chain is the naturality of `a` at the same letters are read as vertical mates (`assocInvNat_symm_eq_vmate_weak`)
* **the chain is the identity** (`viaLowerHeadX₀_eq_refl`); `viaLowerHead_path_eq_mirrorSteps : (the head path) = Frame₀ᵐ ≪≫ r1ᵐ ≪≫ … ≪≫ r6ᵐ`; **`viaLowerHead_path_eq_reduce₀`**: the body of `thetaMirrorViaLowerHeadPath R R' S S'` is `cyclicShiftMirrorReduce₀ S S' R R'` — (L), the head half of (u6)

Continued in Header.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₄₀₃_eq_F₄₀₄g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₄₀₃ R R' S S' = cyclicShiftViaLowerHeadF₄₀₄g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₄₀₃ cyclicShiftViaLowerHeadF₄₀₄g cyclicShiftViaLowerHeadL₁₄₀₂ cyclicShiftViaLowerHeadSeg₇₄₂ cyclicShiftViaLowerHeadPairC₁₃₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 47. -/
def cyclicShiftViaLowerHeadF₄₀₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₃ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S))) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R R') S) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₄g_eq_F₄₀₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₄g R R' S S' = cyclicShiftViaLowerHeadF₄₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₄g cyclicShiftViaLowerHeadF₄₀₄
  rw [viaLowerHeadPairC₁₃₂_eq]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₇₆₄ (R R' S S' : B) :
    𝟙 ((S' ⊗ R) ⊗ (R' ⊗ S)) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    assocUnit S' R (R' ⊗ S) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso ((compCounit₂ (assocCounit S' (R ⊗ R') S) (whiskerLeftEquivCounit S' (assocCounit R R' S))).symm) (assocInv S' R (R' ⊗ S))) ≪⊗≫
    Iso.refl _

/-- `Seg₇₆₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₄₀₄ (R R' S S' : B) :
    𝟙 ((S' ⊗ R) ⊗ (R' ⊗ S)) ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₇₆₄ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S' R R') S).symm) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₇₆₂_eq_L₁₄₀₄ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₂ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₆₂ cyclicShiftViaLowerHeadL₁₄₀₄ compCounit₂ cyclicShiftViaLowerHeadSeg₇₆₄ compCounit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `Seg₇₆₃` with `Seg₇₆₂` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₄₀₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₄₀₄ R R' S S') (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (assocCounit S' R (R' ⊗ S)) ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadSeg₇₆₃_eq_L₁₄₀₅ (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₃ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₆₃ cyclicShiftViaLowerHeadL₁₄₀₅
  rw [viaLowerHeadSeg₇₆₂_eq_L₁₄₀₄]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₇₆₅ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₄ R R' S S') (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    Iso.refl _

/-- `Seg₇₆₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₄₀₆ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S' ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso ((whiskerRightEquivCounit (assocCounit S' R R') S).symm) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (assocCounit S' R (R' ⊗ S)) ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₄₀₅_eq_L₁₄₀₆ (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₄₀₅ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₄₀₅ cyclicShiftViaLowerHeadL₁₄₀₆ cyclicShiftViaLowerHeadL₁₄₀₄ cyclicShiftViaLowerHeadSeg₇₆₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadSeg₇₆₃_eq_L₁₄₀₆_cut (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₃ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₆ R R' S S' := by
  rw [viaLowerHeadSeg₇₆₃_eq_L₁₄₀₅, viaLowerHeadL₁₄₀₅_eq_L₁₄₀₆]

/-- `F₄₀₄` with `Seg₇₆₃` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₄₀₇ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₄₀₆ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (Iso.refl ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S))) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R R') S) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₄_eq_L₁₄₀₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₄ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₄ cyclicShiftViaLowerHeadL₁₄₀₇
  rw [viaLowerHeadSeg₇₆₃_eq_L₁₄₀₆_cut]

/-- A block of consecutive cells, exchanged as one cell. -/
def cyclicShiftViaLowerHeadPair₂₂₇Y (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≅
      𝟙 (S' ⊗ ((R ⊗ R') ⊗ S)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (assocCounit S' R (R' ⊗ S)) ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    (whiskerLeftEquivUnit S' (assocUnit R R' S)).symm ≪⊗≫
    Iso.refl _

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₂₂₇ (R R' S S' : B) := whiskerRightIso ((whiskerRightEquivCounit (assocCounit S' R R') S).symm) _ ≪≫ whiskerLeftIso _ (whiskerLeftIso (assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S'))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₂₂₇x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftIso (assoc S' (R ⊗ R') S) (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S')) ≪≫ whiskerRightIso ((whiskerRightEquivCounit (assocCounit S' R R') S).symm) _

theorem viaLowerHeadPair₂₂₇_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₂₂₇ R R' S S' = cyclicShiftViaLowerHeadPair₂₂₇x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction after the mate forms, reduction step 48 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₀₅g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R R') S) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₄₀₇_eq_F₄₀₅g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₄₀₇ R R' S S' = cyclicShiftViaLowerHeadF₄₀₅g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₄₀₇ cyclicShiftViaLowerHeadF₄₀₅g cyclicShiftViaLowerHeadL₁₄₀₆ cyclicShiftViaLowerHeadPair₂₂₇ cyclicShiftViaLowerHeadPair₂₂₇Y
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 48. -/
def cyclicShiftViaLowerHeadF₄₀₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇x R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' R R') S) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₅g_eq_F₄₀₅ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₅g R R' S S' = cyclicShiftViaLowerHeadF₄₀₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₅g cyclicShiftViaLowerHeadF₄₀₅
  rw [viaLowerHeadPair₂₂₇_eq]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₃₃ (R R' S S' : B) := ((whiskerRightEquivCounit (assocCounit S' R R') S).symm) ≪≫ (whiskerRightEquivCounit (assocCounit S' R R') S)

theorem viaLowerHeadPairC₁₃₃_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₃₃ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction after the mate forms, reduction step 48 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₀₆g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₃₃ R R' S S') (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₄₀₅_eq_F₄₀₆g (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₅ R R' S S' = cyclicShiftViaLowerHeadF₄₀₆g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₅ cyclicShiftViaLowerHeadF₄₀₆g cyclicShiftViaLowerHeadPair₂₂₇x cyclicShiftViaLowerHeadPairC₁₃₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 48. -/
def cyclicShiftViaLowerHeadF₄₀₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₆g_eq_F₄₀₆ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₆g R R' S S' = cyclicShiftViaLowerHeadF₄₀₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₆g cyclicShiftViaLowerHeadF₄₀₆
  rw [viaLowerHeadPairC₁₃₃_eq]

/-- The end junction after the mate forms, reduction step 49 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₀₇g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerRightIso (whiskerRightIso (assocUnit S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))) ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso ((compCounit₂ (assocCounit S' (R ⊗ R') S) (whiskerLeftEquivCounit S' (assocCounit R R' S))).symm) (assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₇₆₅_eq_F₄₀₇g (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S' = cyclicShiftViaLowerHeadF₄₀₇g R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₆₅ cyclicShiftViaLowerHeadF₄₀₇g cyclicShiftViaLowerHeadSeg₇₆₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 49. -/
def cyclicShiftViaLowerHeadF₄₀₇ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerRightIso (λ_ (assoc S' R (R' ⊗ S)) ≪≫ (ρ_ (assoc S' R (R' ⊗ S))).symm ≪≫ whiskerLeftIso (assoc S' R (R' ⊗ S)) ((assocCounit S' R (R' ⊗ S)).symm) ≪≫ (α_ (assoc S' R (R' ⊗ S)) (assocInv S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))).symm) ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso ((compCounit₂ (assocCounit S' (R ⊗ R') S) (whiskerLeftEquivCounit S' (assocCounit R R' S))).symm) (assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₇g_eq_F₄₀₇ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₇g R R' S S' = cyclicShiftViaLowerHeadF₄₀₇ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₇g cyclicShiftViaLowerHeadF₄₀₇
  rw [show whiskerRightIso (assocUnit S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S)) = λ_ (assoc S' R (R' ⊗ S)) ≪≫ (ρ_ (assoc S' R (R' ⊗ S))).symm ≪≫ whiskerLeftIso (assoc S' R (R' ⊗ S)) ((assocCounit S' R (R' ⊗ S)).symm) ≪≫ (α_ (assoc S' R (R' ⊗ S)) (assocInv S' R (R' ⊗ S)) (assoc S' R (R' ⊗ S))).symm from whiskerRightIso_unit_eq_of_triangle (assocUnit S' R (R' ⊗ S)) (assocCounit S' R (R' ⊗ S)) (assocUnit_assocCounit_left S' R (R' ⊗ S))]

theorem viaLowerHeadSeg₇₆₅_eq_F₄₀₇_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₅ R R' S S' = cyclicShiftViaLowerHeadF₄₀₇ R R' S S' := by
  rw [viaLowerHeadSeg₇₆₅_eq_F₄₀₇g, viaLowerHeadF₄₀₇g_eq_F₄₀₇]

/-- `F₄₀₆` with `Seg₇₆₅` replaced by `F₄₀₇`. -/
def cyclicShiftViaLowerHeadD₈₃₂ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₄₀₇ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₆_eq_D₈₃₂ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₆ R R' S S' = cyclicShiftViaLowerHeadD₈₃₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₆ cyclicShiftViaLowerHeadD₈₃₂
  rw [viaLowerHeadSeg₇₆₅_eq_F₄₀₇_d]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₂₂₈ (R R' S S' : B) := whiskerLeftIso _ ((assocCounit S' R (R' ⊗ S)).symm) ≪≫ whiskerRightIso ((compCounit₂ (assocCounit S' (R ⊗ R') S) (whiskerLeftEquivCounit S' (assocCounit R R' S))).symm) _

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₂₂₈x (R R' S S' : B) := whiskerRightIso ((compCounit₂ (assocCounit S' (R ⊗ R') S) (whiskerLeftEquivCounit S' (assocCounit R R' S))).symm) _ ≪≫ whiskerLeftIso _ ((assocCounit S' R (R' ⊗ S)).symm)

theorem viaLowerHeadPair₂₂₈_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₂₂₈ R R' S S' = cyclicShiftViaLowerHeadPair₂₂₈x R R' S S' :=
  whiskerIso_exchange_left_right _ _

/-- The end junction after the mate forms, reduction step 49 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₀₈g (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₈ R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₄₀₇_eq_F₄₀₈g (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₇ R R' S S' = cyclicShiftViaLowerHeadF₄₀₈g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₇ cyclicShiftViaLowerHeadF₄₀₈g cyclicShiftViaLowerHeadPair₂₂₈
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 49. -/
def cyclicShiftViaLowerHeadF₄₀₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₈x R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₈g_eq_F₄₀₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₈g R R' S S' = cyclicShiftViaLowerHeadF₄₀₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₈g cyclicShiftViaLowerHeadF₄₀₈
  rw [viaLowerHeadPair₂₂₈_eq]

theorem viaLowerHeadF₄₀₇_eq_F₄₀₈_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₇ R R' S S' = cyclicShiftViaLowerHeadF₄₀₈ R R' S S' := by
  rw [viaLowerHeadF₄₀₇_eq_F₄₀₈g, viaLowerHeadF₄₀₈g_eq_F₄₀₈]

/-- `D₈₃₂` with `F₄₀₇` replaced by `F₄₀₈`. -/
def cyclicShiftViaLowerHeadD₈₃₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadF₄₀₈ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₃₂_eq_D₈₃₃ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₃₂ R R' S S' = cyclicShiftViaLowerHeadD₈₃₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₃₂ cyclicShiftViaLowerHeadD₈₃₃
  rw [viaLowerHeadF₄₀₇_eq_F₄₀₈_d]

/-- A segment of consecutive cells. -/
def cyclicShiftViaLowerHeadSeg₇₆₆ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerRightIso ((compCounit₂ (assocCounit S' (R ⊗ R') S) (whiskerLeftEquivCounit S' (assocCounit R R' S))).symm) ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    Iso.refl _

/-- `F₄₀₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₄₀₈ (R R' S S' : B) :
    assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (cyclicShiftViaLowerHeadSeg₇₆₆ R R' S S') ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso ((assocCounit S' R (R' ⊗ S)).symm) ((𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₄₀₈_eq_L₁₄₀₈ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₈ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₈ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₈ cyclicShiftViaLowerHeadL₁₄₀₈ cyclicShiftViaLowerHeadPair₂₂₈x cyclicShiftViaLowerHeadSeg₇₆₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `D₈₃₃` with `F₄₀₈` cut into segments. -/
def cyclicShiftViaLowerHeadL₁₄₀₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadL₁₄₀₈ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPair₂₂₇Y R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S) (whiskerRightIso (Iso.refl (𝟙 _)) (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₃₃_eq_L₁₄₀₉ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₃₃ R R' S S' = cyclicShiftViaLowerHeadL₁₄₀₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₃₃ cyclicShiftViaLowerHeadL₁₄₀₉
  rw [viaLowerHeadF₄₀₈_eq_L₁₄₀₈]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₃₄ (R R' S S' : B) := ((assocCounit S' R (R' ⊗ S)).symm) ≪≫ (assocCounit S' R (R' ⊗ S))

theorem viaLowerHeadPairC₁₃₄_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₃₄ R R' S S' = Iso.refl _ :=
  Iso.symm_self_id _

/-- The end junction after the mate forms, reduction step 49 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₀₉g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₆ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₃₄ R R' S S') ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadL₁₄₀₉_eq_F₄₀₉g (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₄₀₉ R R' S S' = cyclicShiftViaLowerHeadF₄₀₉g R R' S S' := by
  unfold cyclicShiftViaLowerHeadL₁₄₀₉ cyclicShiftViaLowerHeadF₄₀₉g cyclicShiftViaLowerHeadL₁₄₀₈ cyclicShiftViaLowerHeadPair₂₂₇Y cyclicShiftViaLowerHeadPairC₁₃₄
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 49. -/
def cyclicShiftViaLowerHeadF₄₀₉ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadSeg₇₆₆ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₉g_eq_F₄₀₉ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₉g R R' S S' = cyclicShiftViaLowerHeadF₄₀₉ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₉g cyclicShiftViaLowerHeadF₄₀₉
  rw [viaLowerHeadPairC₁₃₄_eq]

/-- The end junction after the mate forms, reduction step 50 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₁₀g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R R' S)).symm) ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerRightIso ((assocCounit S' (R ⊗ R') S).symm) ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadSeg₇₆₆_eq_F₄₁₀g (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₆ R R' S S' = cyclicShiftViaLowerHeadF₄₁₀g R R' S S' := by
  unfold cyclicShiftViaLowerHeadSeg₇₆₆ cyclicShiftViaLowerHeadF₄₁₀g compCounit₂
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 50. -/
def cyclicShiftViaLowerHeadF₄₁₀ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (assocCounit S' (R ⊗ R') S) ≪⊗≫
    (λ_ ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪≫ (ρ_ ((𝟙 S' ⊗ₘ assocInv R R' S))).symm ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪≫ (α_ ((𝟙 S' ⊗ₘ assocInv R R' S)) ((𝟙 S' ⊗ₘ assoc R R' S)) ((𝟙 S' ⊗ₘ assocInv R R' S))).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerRightIso ((assocCounit S' (R ⊗ R') S).symm) ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₁₀g_eq_F₄₁₀ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₀g R R' S S' = cyclicShiftViaLowerHeadF₄₁₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₁₀g cyclicShiftViaLowerHeadF₄₁₀
  rw [show whiskerRightIso ((whiskerLeftEquivCounit S' (assocCounit R R' S)).symm) ((𝟙 S' ⊗ₘ assocInv R R' S)) = λ_ ((𝟙 S' ⊗ₘ assocInv R R' S)) ≪≫ (ρ_ ((𝟙 S' ⊗ₘ assocInv R R' S))).symm ≪≫ whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪≫ (α_ ((𝟙 S' ⊗ₘ assocInv R R' S)) ((𝟙 S' ⊗ₘ assoc R R' S)) ((𝟙 S' ⊗ₘ assocInv R R' S))).symm from whiskerRightIso_unit_eq_of_triangle ((whiskerLeftEquivCounit S' (assocCounit R R' S)).symm) ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) (whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_left S' R R' S)]

theorem viaLowerHeadSeg₇₆₆_eq_F₄₁₀_d (R R' S S' : B) : cyclicShiftViaLowerHeadSeg₇₆₆ R R' S S' = cyclicShiftViaLowerHeadF₄₁₀ R R' S S' := by
  rw [viaLowerHeadSeg₇₆₆_eq_F₄₁₀g, viaLowerHeadF₄₁₀g_eq_F₄₁₀]

/-- `F₄₀₉` with `Seg₇₆₆` replaced by `F₄₁₀`. -/
def cyclicShiftViaLowerHeadD₈₃₄ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadF₄₁₀ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₀₉_eq_D₈₃₄ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₀₉ R R' S S' = cyclicShiftViaLowerHeadD₈₃₄ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₀₉ cyclicShiftViaLowerHeadD₈₃₄
  rw [viaLowerHeadSeg₇₆₆_eq_F₄₁₀_d]

/-- Exchange pair (before). -/
def cyclicShiftViaLowerHeadPair₂₂₉ (R R' S S' : B) := whiskerRightIso (assocCounit S' (R ⊗ R') S) _ ≪≫ whiskerLeftIso _ (whiskerLeftEquivUnit S' (assocUnit R R' S))

/-- Exchange pair (after). -/
def cyclicShiftViaLowerHeadPair₂₂₉x (R R' S S' : B) := whiskerLeftIso _ (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪≫ whiskerRightIso (assocCounit S' (R ⊗ R') S) _

theorem viaLowerHeadPair₂₂₉_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPair₂₂₉ R R' S S' = cyclicShiftViaLowerHeadPair₂₂₉x R R' S S' :=
  (whiskerIso_exchange_left_right _ _).symm

/-- The end junction after the mate forms, reduction step 50 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₁₁g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (cyclicShiftViaLowerHeadPair₂₂₉ R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerRightIso ((assocCounit S' (R ⊗ R') S).symm) ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₄₁₀_eq_F₄₁₁g (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₀ R R' S S' = cyclicShiftViaLowerHeadF₄₁₁g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₁₀ cyclicShiftViaLowerHeadF₄₁₁g cyclicShiftViaLowerHeadPair₂₂₉
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 50. -/
def cyclicShiftViaLowerHeadF₄₁₁ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (cyclicShiftViaLowerHeadPair₂₂₉x R R' S S') ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerRightIso ((assocCounit S' (R ⊗ R') S).symm) ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₁₁g_eq_F₄₁₁ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₁g R R' S S' = cyclicShiftViaLowerHeadF₄₁₁ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₁₁g cyclicShiftViaLowerHeadF₄₁₁
  rw [viaLowerHeadPair₂₂₉_eq]

theorem viaLowerHeadF₄₁₀_eq_F₄₁₁_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₀ R R' S S' = cyclicShiftViaLowerHeadF₄₁₁ R R' S S' := by
  rw [viaLowerHeadF₄₁₀_eq_F₄₁₁g, viaLowerHeadF₄₁₁g_eq_F₄₁₁]

/-- `D₈₃₄` with `F₄₁₀` replaced by `F₄₁₁`. -/
def cyclicShiftViaLowerHeadD₈₃₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadF₄₁₁ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₃₄_eq_D₈₃₅ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₃₄ R R' S S' = cyclicShiftViaLowerHeadD₈₃₅ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₃₄ cyclicShiftViaLowerHeadD₈₃₅
  rw [viaLowerHeadF₄₁₀_eq_F₄₁₁_d]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₃₅ (R R' S S' : B) := (assocCounit S' (R ⊗ R') S) ≪≫ ((assocCounit S' (R ⊗ R') S).symm)

theorem viaLowerHeadPairC₁₃₅_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₃₅ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The end junction after the mate forms, reduction step 50 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₁₂g (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₃₅ R R' S S') ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadF₄₁₁_eq_F₄₁₂g (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₁ R R' S S' = cyclicShiftViaLowerHeadF₄₁₂g R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₁₁ cyclicShiftViaLowerHeadF₄₁₂g cyclicShiftViaLowerHeadPair₂₂₉x cyclicShiftViaLowerHeadPairC₁₃₅
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 50. -/
def cyclicShiftViaLowerHeadF₄₁₂ (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≅
      (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪⊗≫
    whiskerLeftIso ((𝟙 S' ⊗ₘ assocInv R R' S)) (whiskerRightIso (Iso.refl (assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S)) ((𝟙 S' ⊗ₘ assoc R R' S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₁₂g_eq_F₄₁₂ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₂g R R' S S' = cyclicShiftViaLowerHeadF₄₁₂ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₁₂g cyclicShiftViaLowerHeadF₄₁₂
  rw [viaLowerHeadPairC₁₃₅_eq]

theorem viaLowerHeadF₄₁₁_eq_F₄₁₂_d (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₁ R R' S S' = cyclicShiftViaLowerHeadF₄₁₂ R R' S S' := by
  rw [viaLowerHeadF₄₁₁_eq_F₄₁₂g, viaLowerHeadF₄₁₂g_eq_F₄₁₂]

/-- `D₈₃₅` with `F₄₁₁` replaced by `F₄₁₂`. -/
def cyclicShiftViaLowerHeadD₈₃₆ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S)) (whiskerRightIso (cyclicShiftViaLowerHeadF₄₁₂ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S)) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadD₈₃₅_eq_D₈₃₆ (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₃₅ R R' S S' = cyclicShiftViaLowerHeadD₈₃₆ R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₃₅ cyclicShiftViaLowerHeadD₈₃₆
  rw [viaLowerHeadF₄₁₁_eq_F₄₁₂_d]

/-- An inverse pair. -/
def cyclicShiftViaLowerHeadPairC₁₃₆ (R R' S S' : B) := (whiskerLeftEquivUnit S' (assocUnit R R' S)) ≪≫ ((whiskerLeftEquivUnit S' (assocUnit R R' S)).symm)

theorem viaLowerHeadPairC₁₃₆_eq (R R' S S' : B) : cyclicShiftViaLowerHeadPairC₁₃₆ R R' S S' = Iso.refl _ :=
  Iso.self_symm_id _

/-- The end junction after the mate forms, reduction step 51 — the cells of the step gathered. -/
def cyclicShiftViaLowerHeadF₄₁₃g (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (cyclicShiftViaLowerHeadPairC₁₃₆ R R' S S') ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadD₈₃₆_eq_F₄₁₃g (R R' S S' : B) : cyclicShiftViaLowerHeadD₈₃₆ R R' S S' = cyclicShiftViaLowerHeadF₄₁₃g R R' S S' := by
  unfold cyclicShiftViaLowerHeadD₈₃₆ cyclicShiftViaLowerHeadF₄₁₃g cyclicShiftViaLowerHeadF₄₁₂ cyclicShiftViaLowerHeadPairC₁₃₆
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The end junction after the mate forms, reduction step 51. -/
def cyclicShiftViaLowerHeadF₄₁₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (Iso.refl (𝟙 _)) ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R ≫ assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadF₄₁₃g_eq_F₄₁₃ (R R' S S' : B) : cyclicShiftViaLowerHeadF₄₁₃g R R' S S' = cyclicShiftViaLowerHeadF₄₁₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadF₄₁₃g cyclicShiftViaLowerHeadF₄₁₃
  rw [viaLowerHeadPairC₁₃₆_eq]

theorem viaLowerHead_ck_I_1 (R R' S S' : B) : cyclicShiftViaLowerHeadD₆₈₉ R R' S S' = cyclicShiftViaLowerHeadL₁₃₀₃ R R' S S' := by
  rw [viaLowerHeadD₆₈₉_eq_D₆₉₃, viaLowerHeadD₆₉₃_eq_D₆₉₇, viaLowerHeadD₆₉₇_eq_D₇₀₂, viaLowerHeadD₇₀₂_eq_D₇₀₄, viaLowerHeadD₇₀₄_eq_D₇₁₁, viaLowerHeadD₇₁₁_eq_D₇₁₅, viaLowerHeadD₇₁₅_eq_D₇₁₇, viaLowerHeadD₇₁₇_eq_D₇₁₉, viaLowerHeadD₇₁₉_eq_D₇₂₁, viaLowerHeadD₇₂₁_eq_D₇₂₃, viaLowerHeadD₇₂₃_eq_L₁₁₄₇, viaLowerHeadL₁₁₄₇_eq_L₁₁₄₉, viaLowerHeadL₁₁₄₉_eq_F₃₀₃g, viaLowerHeadF₃₀₃g_eq_F₃₀₃, viaLowerHeadF₃₀₃_eq_L₁₁₅₁, viaLowerHeadL₁₁₅₁_eq_F₃₀₄g, viaLowerHeadF₃₀₄g_eq_F₃₀₄, viaLowerHeadF₃₀₄_eq_L₁₁₅₃, viaLowerHeadL₁₁₅₃_eq_F₃₀₅g, viaLowerHeadF₃₀₅g_eq_F₃₀₅, viaLowerHeadF₃₀₅_eq_F₃₀₆g, viaLowerHeadF₃₀₆g_eq_F₃₀₆, viaLowerHeadF₃₀₆_eq_L₁₁₅₅, viaLowerHeadL₁₁₅₅_eq_F₃₀₇g, viaLowerHeadF₃₀₇g_eq_F₃₀₇, viaLowerHeadF₃₀₇_eq_L₁₁₅₇, viaLowerHeadL₁₁₅₇_eq_F₃₀₈g, viaLowerHeadF₃₀₈g_eq_F₃₀₈, viaLowerHeadF₃₀₈_eq_F₃₀₉g, viaLowerHeadF₃₀₉g_eq_F₃₀₉, viaLowerHeadF₃₀₉_eq_F₃₁₀g, viaLowerHeadF₃₁₀g_eq_F₃₁₀, viaLowerHeadF₃₁₀_eq_L₁₁₆₁, viaLowerHeadL₁₁₆₁_eq_F₃₁₁g, viaLowerHeadF₃₁₁g_eq_F₃₁₁, viaLowerHeadF₃₁₁_eq_L₁₁₆₅, viaLowerHeadL₁₁₆₅_eq_F₃₁₂g, viaLowerHeadF₃₁₂g_eq_F₃₁₂, viaLowerHeadF₃₁₂_eq_L₁₁₆₇, viaLowerHeadL₁₁₆₇_eq_F₃₁₃g, viaLowerHeadF₃₁₃g_eq_F₃₁₃, viaLowerHeadF₃₁₃_eq_L₁₁₆₉, viaLowerHeadL₁₁₆₉_eq_F₃₁₄g, viaLowerHeadF₃₁₄g_eq_F₃₁₄, viaLowerHeadF₃₁₄_eq_F₃₁₅g, viaLowerHeadF₃₁₅g_eq_F₃₁₅, viaLowerHeadF₃₁₅_eq_D₇₂₄, viaLowerHeadD₇₂₄_eq_D₇₂₅, viaLowerHeadD₇₂₅_eq_D₇₂₆, viaLowerHeadD₇₂₆_eq_D₇₂₇, viaLowerHeadD₇₂₇_eq_D₇₂₈, viaLowerHeadD₇₂₈_eq_D₇₃₃, viaLowerHeadD₇₃₃_eq_D₇₃₆, viaLowerHeadD₇₃₆_eq_D₇₃₉, viaLowerHeadD₇₃₉_eq_D₇₄₂, viaLowerHeadD₇₄₂_eq_D₇₄₅, viaLowerHeadD₇₄₅_eq_D₇₄₈, viaLowerHeadD₇₄₈_eq_D₇₅₁, viaLowerHeadD₇₅₁_eq_D₇₅₄, viaLowerHeadD₇₅₄_eq_D₇₅₇, viaLowerHeadD₇₅₇_eq_D₇₅₉, viaLowerHeadD₇₅₉_eq_L₁₂₀₃, viaLowerHeadL₁₂₀₃_eq_L₁₂₀₇, viaLowerHeadL₁₂₀₇_eq_F₃₃₁g, viaLowerHeadF₃₃₁g_eq_F₃₃₁, viaLowerHeadF₃₃₁_eq_L₁₂₁₃, viaLowerHeadL₁₂₁₃_eq_F₃₃₂g, viaLowerHeadF₃₃₂g_eq_F₃₃₂, viaLowerHeadF₃₃₂_eq_L₁₂₁₄, viaLowerHeadL₁₂₁₄_eq_D₇₆₀, viaLowerHeadD₇₆₀_eq_L₁₂₁₈, viaLowerHeadL₁₂₁₈_eq_L₁₂₂₆, viaLowerHeadL₁₂₂₆_eq_F₃₃₄g, viaLowerHeadF₃₃₄g_eq_F₃₃₄, viaLowerHeadF₃₃₄_eq_L₁₂₃₀, viaLowerHeadL₁₂₃₀_eq_L₁₂₃₆, viaLowerHeadL₁₂₃₆_eq_F₃₃₅g, viaLowerHeadF₃₃₅g_eq_F₃₃₅, viaLowerHeadF₃₃₅_eq_L₁₂₄₂, viaLowerHeadL₁₂₄₂_eq_F₃₃₆g, viaLowerHeadF₃₃₆g_eq_F₃₃₆, viaLowerHeadF₃₃₆_eq_D₇₆₃, viaLowerHeadD₇₆₃_eq_D₇₆₄, viaLowerHeadD₇₆₄_eq_L₁₂₄₆, viaLowerHeadL₁₂₄₆_eq_L₁₂₅₄, viaLowerHeadL₁₂₅₄_eq_F₃₃₉g, viaLowerHeadF₃₃₉g_eq_F₃₃₉, viaLowerHeadF₃₃₉_eq_F₃₄₀g, viaLowerHeadF₃₄₀g_eq_F₃₄₀, viaLowerHeadF₃₄₀_eq_L₁₂₆₀, viaLowerHeadL₁₂₆₀_eq_F₃₄₁g, viaLowerHeadF₃₄₁g_eq_F₃₄₁, viaLowerHeadF₃₄₁_eq_L₁₂₆₁, viaLowerHeadL₁₂₆₁_eq_D₇₆₅, viaLowerHeadD₇₆₅_eq_L₁₂₆₃, viaLowerHeadL₁₂₆₃_eq_L₁₂₆₇, viaLowerHeadL₁₂₆₇_eq_F₃₄₃g, viaLowerHeadF₃₄₃g_eq_F₃₄₃, viaLowerHeadF₃₄₃_eq_D₇₆₈, viaLowerHeadD₇₆₈_eq_D₇₇₁, viaLowerHeadD₇₇₁_eq_D₇₇₄, viaLowerHeadD₇₇₄_eq_D₇₇₅, viaLowerHeadD₇₇₅_eq_D₇₇₆, viaLowerHeadD₇₇₆_eq_D₇₇₇, viaLowerHeadD₇₇₇_eq_D₇₇₈, viaLowerHeadD₇₇₈_eq_D₇₇₉, viaLowerHeadD₇₇₉_eq_D₇₈₀, viaLowerHeadD₇₈₀_eq_D₇₈₁, viaLowerHeadD₇₈₁_eq_D₇₈₂, viaLowerHeadD₇₈₂_eq_L₁₂₈₇, viaLowerHeadL₁₂₈₇_eq_L₁₂₉₁, viaLowerHeadL₁₂₉₁_eq_F₃₅₅g, viaLowerHeadF₃₅₅g_eq_F₃₅₅, viaLowerHeadF₃₅₅_eq_D₇₈₃, viaLowerHeadD₇₈₃_eq_L₁₂₉₅, viaLowerHeadL₁₂₉₅_eq_L₁₃₀₁, viaLowerHeadL₁₃₀₁_eq_F₃₅₇g, viaLowerHeadF₃₅₇g_eq_F₃₅₇, viaLowerHeadF₃₅₇_eq_D₇₈₄, viaLowerHeadD₇₈₄_eq_L₁₃₀₃]

theorem viaLowerHead_ck_I_2 (R R' S S' : B) : cyclicShiftViaLowerHeadL₁₃₀₃ R R' S S' = cyclicShiftViaLowerHeadF₄₁₃ R R' S S' := by
  rw [viaLowerHeadL₁₃₀₃_eq_L₁₃₀₉, viaLowerHeadL₁₃₀₉_eq_F₃₅₉g, viaLowerHeadF₃₅₉g_eq_F₃₅₉, viaLowerHeadF₃₅₉_eq_D₇₈₅, viaLowerHeadD₇₈₅_eq_L₁₃₁₅, viaLowerHeadL₁₃₁₅_eq_L₁₃₁₉, viaLowerHeadL₁₃₁₉_eq_F₃₆₁g, viaLowerHeadF₃₆₁g_eq_F₃₆₁, viaLowerHeadF₃₆₁_eq_D₇₈₆, viaLowerHeadD₇₈₆_eq_L₁₃₂₅, viaLowerHeadL₁₃₂₅_eq_L₁₃₂₉, viaLowerHeadL₁₃₂₉_eq_F₃₆₃g, viaLowerHeadF₃₆₃g_eq_F₃₆₃, viaLowerHeadF₃₆₃_eq_D₇₈₇, viaLowerHeadD₇₈₇_eq_L₁₃₃₃, viaLowerHeadL₁₃₃₃_eq_L₁₃₃₅, viaLowerHeadL₁₃₃₅_eq_F₃₆₅g, viaLowerHeadF₃₆₅g_eq_F₃₆₅, viaLowerHeadF₃₆₅_eq_D₇₈₈, viaLowerHeadD₇₈₈_eq_L₁₃₄₁, viaLowerHeadL₁₃₄₁_eq_L₁₃₄₃, viaLowerHeadL₁₃₄₃_eq_F₃₆₇g, viaLowerHeadF₃₆₇g_eq_F₃₆₇, viaLowerHeadF₃₆₇_eq_L₁₃₄₇, viaLowerHeadL₁₃₄₇_eq_L₁₃₅₁, viaLowerHeadL₁₃₅₁_eq_F₃₆₈g, viaLowerHeadF₃₆₈g_eq_F₃₆₈, viaLowerHeadF₃₆₈_eq_F₃₆₉g, viaLowerHeadF₃₆₉g_eq_F₃₆₉, viaLowerHeadF₃₆₉_eq_F₃₇₀g, viaLowerHeadF₃₇₀g_eq_F₃₇₀, viaLowerHeadF₃₇₀_eq_L₁₃₅₅, viaLowerHeadL₁₃₅₅_eq_F₃₇₁g, viaLowerHeadF₃₇₁g_eq_F₃₇₁, viaLowerHeadF₃₇₁_eq_L₁₃₅₆, viaLowerHeadL₁₃₅₆_eq_D₇₈₉, viaLowerHeadD₇₈₉_eq_D₇₉₀, viaLowerHeadD₇₉₀_eq_L₁₃₆₆, viaLowerHeadL₁₃₆₆_eq_F₃₇₄g, viaLowerHeadF₃₇₄g_eq_F₃₇₄, viaLowerHeadF₃₇₄_eq_L₁₃₆₈, viaLowerHeadL₁₃₆₈_eq_F₃₇₅g, viaLowerHeadF₃₇₅g_eq_F₃₇₅, viaLowerHeadF₃₇₅_eq_L₁₃₇₀, viaLowerHeadL₁₃₇₀_eq_L₁₃₇₂, viaLowerHeadL₁₃₇₂_eq_F₃₇₆g, viaLowerHeadF₃₇₆g_eq_F₃₇₆, viaLowerHeadF₃₇₆_eq_F₃₇₇g, viaLowerHeadF₃₇₇g_eq_F₃₇₇, viaLowerHeadF₃₇₇_eq_D₇₉₁, viaLowerHeadD₇₉₁_eq_D₇₉₂, viaLowerHeadD₇₉₂_eq_D₇₉₄, viaLowerHeadD₇₉₄_eq_D₇₉₆, viaLowerHeadD₇₉₆_eq_D₇₉₈, viaLowerHeadD₇₉₈_eq_D₈₀₀, viaLowerHeadD₈₀₀_eq_D₈₀₂, viaLowerHeadD₈₀₂_eq_D₈₀₄, viaLowerHeadD₈₀₄_eq_D₈₀₆, viaLowerHeadD₈₀₆_eq_D₈₀₈, viaLowerHeadD₈₀₈_eq_D₈₁₀, viaLowerHeadD₈₁₀_eq_D₈₁₂, viaLowerHeadD₈₁₂_eq_D₈₁₄, viaLowerHeadD₈₁₄_eq_D₈₁₆, viaLowerHeadD₈₁₆_eq_D₈₁₈, viaLowerHeadD₈₁₈_eq_D₈₂₀, viaLowerHeadD₈₂₀_eq_D₈₂₂, viaLowerHeadD₈₂₂_eq_D₈₂₄, viaLowerHeadD₈₂₄_eq_D₈₂₆, viaLowerHeadD₈₂₆_eq_D₈₂₈, viaLowerHeadD₈₂₈_eq_L₁₃₉₆, viaLowerHeadL₁₃₉₆_eq_F₃₉₈g, viaLowerHeadF₃₉₈g_eq_F₃₉₈, viaLowerHeadF₃₉₈_eq_F₃₉₉g, viaLowerHeadF₃₉₉g_eq_F₃₉₉, viaLowerHeadF₃₉₉_eq_L₁₃₉₇, viaLowerHeadL₁₃₉₇_eq_D₈₂₉, viaLowerHeadD₈₂₉_eq_F₄₀₁g, viaLowerHeadF₄₀₁g_eq_F₄₀₁, viaLowerHeadF₄₀₁_eq_D₈₃₀, viaLowerHeadD₈₃₀_eq_D₈₃₁, viaLowerHeadD₈₃₁_eq_L₁₄₀₃, viaLowerHeadL₁₄₀₃_eq_F₄₀₄g, viaLowerHeadF₄₀₄g_eq_F₄₀₄, viaLowerHeadF₄₀₄_eq_L₁₄₀₇, viaLowerHeadL₁₄₀₇_eq_F₄₀₅g, viaLowerHeadF₄₀₅g_eq_F₄₀₅, viaLowerHeadF₄₀₅_eq_F₄₀₆g, viaLowerHeadF₄₀₆g_eq_F₄₀₆, viaLowerHeadF₄₀₆_eq_D₈₃₂, viaLowerHeadD₈₃₂_eq_D₈₃₃, viaLowerHeadD₈₃₃_eq_L₁₄₀₉, viaLowerHeadL₁₄₀₉_eq_F₄₀₉g, viaLowerHeadF₄₀₉g_eq_F₄₀₉, viaLowerHeadF₄₀₉_eq_D₈₃₄, viaLowerHeadD₈₃₄_eq_D₈₃₅, viaLowerHeadD₈₃₅_eq_D₈₃₆, viaLowerHeadD₈₃₆_eq_F₄₁₃g, viaLowerHeadF₄₁₃g_eq_F₄₁₃]

theorem viaLowerHeadX₀_eq_last (R R' S S' : B) : cyclicShiftViaLowerHeadX₀ R R' S S' = cyclicShiftViaLowerHeadF₄₁₃ R R' S S' := by
  rw [viaLowerHead_ck_start_1, viaLowerHead_ck_red_1, viaLowerHead_ck_red_2, viaLowerHead_ck_yb_1, viaLowerHead_ck_A_1, viaLowerHead_ck_B_1, viaLowerHead_ck_C_1, viaLowerHead_ck_D_1, viaLowerHead_ck_E_1, viaLowerHead_ck_F_1, viaLowerHead_ck_G_1, viaLowerHead_ck_H_1, viaLowerHead_ck_I_1, viaLowerHead_ck_I_2]

end BraidedMonoidalBicategory
end Cattrace
