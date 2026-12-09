import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headaa

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 2

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* the chain `cyclicShiftViaLowerHeadX₀` = (the path `π_{R,S}`, `N1⁻¹`, r1 … r6, ρ) followed by `(Frame₀ᵐ ≪≫ r1ᵐ ≪≫ … ≪≫ r6ᵐ)⁻¹`, on the mirror kit's opened word `cyclicShiftMirrorOpenWord₀ S S' R R'`; `viaLowerHead_steps_eq`
* wrappers: every typed chain definition of the start chain (π's five steps, the path of N1⁻¹ with the two slide paths and the dressing, r1 … r6 with their frames A, B, C, ρ's steps, the mirror kit's Frame₀ᵐ and r1ᵐ … r6ᵐ with their frames, inverted where the chain has them inverted) as a form of its own with the same cells; `cyclicShiftViaLowerHeadX₁` = the start chain on these forms

Continued in Headac.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- The head path followed by the inverses of r6ᵐ, …, r1ᵐ and of `cyclicShiftMirrorFrame₀ S S' R R'`, as the chain `cyclicShiftViaLowerHeadX₀`. -/
theorem viaLowerHead_steps_eq (R R' S S' : B) :
    cyclicShiftViaLowerHeadPath R R' S S' ≪≫ (cyclicShiftViaLowerHeadS6m S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step5 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step4 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step3 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step2 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step1 S S' R R').symm ≪≫ (cyclicShiftMirrorFrame₀ S S' R R').symm = cyclicShiftViaLowerHeadX₀ R R' S S' := by
  unfold cyclicShiftViaLowerHeadPath cyclicShiftViaLowerHeadX₀
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The chain of `cyclicShiftMirrorPiSteps R R' S S'`, as a form of its own. -/
def cyclicShiftViaLowerHeadW₁ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ R R' S S' ≅
      cyclicShiftMirrorPiWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    cyclicShiftMirrorPiStep₁ R R' S S' ≪⊗≫
    cyclicShiftMirrorPiStep₂ R R' S S' ≪⊗≫
    cyclicShiftMirrorPiStep₃ R R' S S' ≪⊗≫
    cyclicShiftMirrorPiStep₄ R R' S S' ≪⊗≫
    cyclicShiftMirrorPiStep₅ R R' S S' ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadW₁_open (R R' S S' : B) : cyclicShiftMirrorPiSteps R R' S S' = cyclicShiftViaLowerHeadW₁ R R' S S' := by
  unfold cyclicShiftMirrorPiSteps cyclicShiftViaLowerHeadW₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The chain of `cyclicShiftMirrorPiStep₁ R R' S S'`, as a form of its own. -/
def cyclicShiftViaLowerHeadW₂ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ R R' S S' ≅
      cyclicShiftMirrorPiWord₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' S) (𝟙 S') (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' S) S' R) (assocInv (S ⊗ R') S' R)) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R))) (whiskerRightIso (cyclicShiftPentR3 S' R' S R) ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

theorem viaLowerHeadW₂_open (R R' S S' : B) : cyclicShiftMirrorPiStep₁ R R' S S' = cyclicShiftViaLowerHeadW₂ R R' S S' := rfl

/-- The cells of `cyclicShiftMirrorPiStep₁ R R' S S'` on the letters they act on. -/
def cyclicShiftViaLowerHeadM₁ (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≅
      (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ assoc S R' (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' S) (𝟙 S') (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' S) S' R) (assocInv (S ⊗ R') S' R)) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R))) (cyclicShiftPentR3 S' R' S R) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftMirrorPiStep₁ R R' S S'` as the one cell `cyclicShiftViaLowerHeadM₁`, whiskered. -/
def cyclicShiftViaLowerHeadW₃ (R R' S S' : B) :
    cyclicShiftMirrorPiWord₀ R R' S S' ≅
      cyclicShiftMirrorPiWord₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftViaLowerHeadM₁ R R' S S') ((𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R)) ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem viaLowerHeadW₂_eq_W₃ (R R' S S' : B) : cyclicShiftViaLowerHeadW₂ R R' S S' = cyclicShiftViaLowerHeadW₃ R R' S S' := by
  unfold cyclicShiftViaLowerHeadW₂ cyclicShiftViaLowerHeadW₃ cyclicShiftViaLowerHeadM₁
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHeadW₃_wrap (R R' S S' : B) : cyclicShiftMirrorPiStep₁ R R' S S' = cyclicShiftViaLowerHeadW₃ R R' S S' := by
  rw [viaLowerHeadW₂_open, viaLowerHeadW₂_eq_W₃]

end BraidedMonoidalBicategory
end Cattrace
