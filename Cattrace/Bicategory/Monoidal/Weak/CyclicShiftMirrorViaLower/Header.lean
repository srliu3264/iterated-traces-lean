import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Headeq

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 122

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* **the chain is the identity** (`viaLowerHeadX₀_eq_refl`); `viaLowerHead_path_eq_mirrorSteps : (the head path) = Frame₀ᵐ ≪≫ r1ᵐ ≪≫ … ≪≫ r6ᵐ`; **`viaLowerHead_path_eq_reduce₀`**: the body of `thetaMirrorViaLowerHeadPath R R' S S'` is `cyclicShiftMirrorReduce₀ S S' R R'` — (L), the head half of (u6)
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- **The head path of (u6) followed by the inverse of the mirror kit's canonical reduction is the identity of the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'`**: after the bricks (BRK-N, BRK-KK, BRK-K twice, with the slot lemmas SL-L, SL-R, SL-mid) every cell of the path has its inverse among the cells of r1ᵐ … r6ᵐ and of the frame change (inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•`). -/
theorem viaLowerHeadX₀_eq_refl (R R' S S' : B) : cyclicShiftViaLowerHeadX₀ R R' S S' = Iso.refl _ := by
  rw [viaLowerHeadX₀_eq_last]
  unfold cyclicShiftViaLowerHeadF₄₁₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

theorem viaLowerHead_steps_refl (R R' S S' : B) :
    cyclicShiftViaLowerHeadPath R R' S S' ≪≫ (cyclicShiftViaLowerHeadS6m S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step5 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step4 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step3 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step2 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step1 S S' R R').symm ≪≫ (cyclicShiftMirrorFrame₀ S S' R R').symm = Iso.refl _ := by
  rw [viaLowerHead_steps_eq, viaLowerHeadX₀_eq_refl]

/-- **The head path of (u6) is the mirror kit's reduction, step by step**: `cyclicShiftViaLowerHeadPath = Frame₀ᵐ ≪≫ r1ᵐ ≪≫ … ≪≫ r6ᵐ` (r6ᵐ in its form with the seven letters). -/
theorem viaLowerHead_path_eq_mirrorSteps (R R' S S' : B) :
    cyclicShiftViaLowerHeadPath R R' S S' = cyclicShiftMirrorFrame₀ S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step1 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step2 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step3 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step4 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step5 S S' R R' ≪≫ cyclicShiftViaLowerHeadS6m S S' R R' := by
  have h := viaLowerHead_steps_refl R R' S S'
  have h2 : (cyclicShiftViaLowerHeadPath R R' S S' ≪≫ (cyclicShiftViaLowerHeadS6m S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step5 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step4 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step3 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step2 S S' R R').symm ≪≫ (cyclicShiftMirrorReduce₀Step1 S S' R R').symm ≪≫ (cyclicShiftMirrorFrame₀ S S' R R').symm) ≪≫ (cyclicShiftMirrorFrame₀ S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step1 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step2 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step3 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step4 S S' R R' ≪≫ cyclicShiftMirrorReduce₀Step5 S S' R R' ≪≫ cyclicShiftViaLowerHeadS6m S S' R R') = cyclicShiftViaLowerHeadPath R R' S S' := by
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  rw [h, Iso.refl_trans] at h2
  exact h2.symm

/-- **(L), the head half of (u6), on the body of `thetaMirrorViaLowerHeadPath`** (the definition lives in the module `…Head`, which imports this one): the path `π_{R,S}`, `N1⁻¹`, `cyclicShiftReduce₀ R R' S S'`, ρ on the opened words equals the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'`. From `viaLowerHead_path_eq_mirrorSteps`; the two sides differ from that statement by the definitions `cyclicShiftReduce₀`, `cyclicShiftMirrorRho`, `cyclicShiftMirrorReduce₀` and by the four copies (`rfl`). -/
theorem viaLowerHead_path_eq_reduce₀ (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
      (cyclicShiftMirrorPiSteps R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorN1Path R R' S S')
      (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftReduce₀ R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫
    (cyclicShiftMirrorRho R R' S S') :
      cyclicShiftMirrorOpenWord₀ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R') = cyclicShiftMirrorReduce₀ S S' R R' :=
  viaLowerHead_path_eq_mirrorSteps R R' S S'

end BraidedMonoidalBicategory
end Cattrace
