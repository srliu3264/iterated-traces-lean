import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Defs
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.N1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.DemateTransparency
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSyllepsisZigzag
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchangeR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5cSL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5cSL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillSlotMidAssocInvIso

/-!
# (u6), the head half (L): the path through the lower kit against the mirror kit's canonical reduction — part 1

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_head_weak` (the head half (L) of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UL, 2026-12-02; statement by hand UA, module `…CyclicShiftMirrorViaLower.Head`). The head path — the opened `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹` (`cyclicShiftMirrorN1Path`), the lower kit's reduction r1 … r6 (`cyclicShiftReduce₀Step1…6`) between the pair crossings, the three steps of ρ — followed by the inverse of the mirror kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (Frame₀ᵐ, r1ᵐ … r6ᵐ) is one chain `cyclicShiftViaLowerHeadX₀` from the opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself (261 primitive cells; the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` are atoms), and this chain is reduced to the identity. Rules, in this order: the far move made of π's tensorator merge and ρ's split is `braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); **BRK-N** `braid_kill_through_interchange_right_eq R R' S' S` (ρ's kill of `ν_{R,R'}` through that far move; the far move it makes cancels r4); SL-L in its `a` form on r5ᵐ's kill (`whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`); SL-R in its `a•` form on r5's kill (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`) and **BRK-KK** `syllepsis_zigzag_after_whiskerRight_eq_refl S' S (R' ⊗ R)` (π's un-kill `ν_{S,S'}⁻¹` against r5's kill `ν_{S',S}`: the one use of the symmetry axiom); SL-L on π's un-kill `ν_{S',R}⁻¹`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` (the un-kill through N1's cell `(breenFramedIsoMirror S' R R')⁻¹`; the new Yang–Baxter cell cancels r1), SL-mid `whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, **BRK-K** `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` (through N1's `(breenFramedIsoMirror S' R S)⁻¹`; the new cell cancels r3), SL-R on ρ's kill `ν_{S',R}` (un-kill and kill cancel); SL-mid in its `a•` form on r2's kill (`whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`), which becomes r2ᵐ's. What is left — N1's two cells of the passing `b_{R',S}` against r1ᵐ, r3ᵐ, the far move of the dressing against r4ᵐ, and the frames of the two kits (pentagonators, naturality squares of `a` and `a•`, units and counits of `a ⊣ a•`, unit constraints) — cancels by exchanges of independent cells, inverse pairs and the triangle identities, after five naturality cells of `a•` are read as mates of `a`'s (`assocInvNat_symm_eq_vmate_weak`). Every step is a definition (a chain on explicit words) or an equation proved by coherence (`bicategory`), by one whisker exchange, or by one cited equation. The definitions `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp`: the four cells whose types mention them have copies with the seven letters written out (`rfl`). Result (last part): **`viaLowerHead_path_eq_reduce₀`**. Written by a copy of hand CR's chain engine (`local/lsptree/Scratch/G1/UL/eng/gen_ul2.py`; reducer: BB2's with hand UR's halving of long exchanges).

This module:
* copies with the letters of the minimal words written out in their types (the defs `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp` and to the coherence instances): `cyclicShiftViaLowerHeadS6` (the lower r6), `cyclicShiftViaLowerHeadS6m` (the mirror r6ᵐ), `cyclicShiftViaLowerHeadRho₁`, `cyclicShiftViaLowerHeadRho₃` (steps 1, 3 of ρ); each equals its original by `rfl`
* the chain `cyclicShiftViaLowerHeadX₀` = (the path `π_{R,S}`, `N1⁻¹`, r1 … r6, ρ) followed by `(Frame₀ᵐ ≪≫ r1ᵐ ≪≫ … ≪≫ r6ᵐ)⁻¹`, on the mirror kit's opened word `cyclicShiftMirrorOpenWord₀ S S' R R'`; `viaLowerHead_steps_eq`

Continued in Headab.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftReduce₀Step6` (r6 of the lower kit) with the seven letters of `cyclicShiftMinWord` written out in its type; the same chain. -/
def cyclicShiftViaLowerHeadS6 (R R' S S' : B) :
    cyclicShiftWord₀₅ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftFrameC R R' S S') (((braid R S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫ whiskerRightIso ((assocInvNat (braid R S') (𝟙 S) (𝟙 R')).symm ≪≫ whiskerRightIso (tensorIdRight (braid R S') S R') (assocInv (S' ⊗ R) S R')) ((assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S' (S ⊗ R) R') ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')) (assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (pentVar₂ S' R S R').symm ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R'))) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R R')) (assocUnit S' S (R' ⊗ R)) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R') (whiskerRightIso (whiskerRightIso (tensorIdLeft S' S (braid R R')).symm (assoc S' S (R' ⊗ R)) ≪≫ assocNat (𝟙 S') (𝟙 S) (braid R R')) (assocInv S' S (R' ⊗ R))) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerRightIso (pentagonator S' S R R').symm ((𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ assocInv S' (S ⊗ R) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S' S R) R') (assoc S' (S ⊗ R) R' ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R'))) (whiskerRightIso (assocCounit S' (S ⊗ R) R') ((𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫ Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))

theorem reduce₀Step6_eq_viaLowerHeadS6 (R R' S S' : B) : cyclicShiftReduce₀Step6 R R' S S' = cyclicShiftViaLowerHeadS6 R R' S S' := rfl

/-- `cyclicShiftMirrorReduce₀Step6` (r6ᵐ of the mirror kit) with the seven letters of `cyclicShiftMirrorMinWord` written out in its type; the same chain. -/
def cyclicShiftViaLowerHeadS6m (R R' S S' : B) :
    cyclicShiftMirrorWord₀₅ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (cyclicShiftMirrorFrameC R R' S S') ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫ whiskerRightIso ((assocNat (𝟙 R') (𝟙 S) (braid S' R)).symm ≪≫ whiskerRightIso (tensorIdLeft R' S (braid S' R)) (assoc R' S (R ⊗ S'))) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (assocInvNat (𝟙 R') (braid S R) (𝟙 S')) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S').symm (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) (assoc (R ⊗ R') S S')) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (pentRev R' R S S').symm (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S') (whiskerRightIso (whiskerLeftEquivCounit R' ((assocUnit R S S').symm)) (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R' (R ⊗ S) S').symm) ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫ Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')

theorem mirrorReduce₀Step6_eq_viaLowerHeadS6m (R R' S S' : B) : cyclicShiftMirrorReduce₀Step6 R R' S S' = cyclicShiftViaLowerHeadS6m R R' S S' := rfl

/-- `cyclicShiftMirrorRhoStep₁` (step 1 of ρ) with the seven letters of `cyclicShiftMinWord` written out in its source; the same chain. -/
def cyclicShiftViaLowerHeadRho₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≫ (braid S' S ⊗ₘ braid R' R) ≅
      cyclicShiftMirrorRhoWord₁ R R' S S' :=
  Iso.refl ((braid S' R ⊗ₘ braid R' S) ≫ ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫ whiskerRightIso (unitBlockMerge (braid S' R) (braid R' S)).symm ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) (cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫ Iso.refl _

theorem mirrorRhoStep₁_eq_viaLowerHeadRho₁ (R R' S S' : B) : cyclicShiftMirrorRhoStep₁ R R' S S' = cyclicShiftViaLowerHeadRho₁ R R' S S' := rfl

/-- `cyclicShiftMirrorRhoStep₃` (step 3 of ρ) with the seven letters of `cyclicShiftMirrorMinWord S S' R R'` written out in its target; the same chain. -/
def cyclicShiftViaLowerHeadRho₃ (R R' S S' : B) :
    cyclicShiftMirrorRhoWord₂ R R' S S' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) (whiskerRightIso (cyclicShiftPentR3 S R S' R').symm ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫ whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')).symm ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S' ≫ assoc S' (S ⊗ R) R') (whiskerRightIso (cyclicShiftPentR0 R' R S S') (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S') (whiskerRightIso (assocUnit S' (S ⊗ R) R').symm ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc (S' ⊗ S) R R') (tensorIdRight (braid S' S) R R').symm ≪≫ (assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ≪⊗≫ Iso.refl ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')

theorem mirrorRhoStep₃_eq_viaLowerHeadRho₃ (R R' S S' : B) : cyclicShiftMirrorRhoStep₃ R R' S S' = cyclicShiftViaLowerHeadRho₃ R R' S S' := rfl

/-- The head path of (u6) followed by the inverse of the mirror kit's canonical reduction, as one chain from the mirror kit's opened word `cyclicShiftMirrorOpenWord₀ S S' R R'` to itself: `π_{R,S}` (`cyclicShiftMirrorPiSteps R R' S S'`), the path of `N1⁻¹`, the lower kit's r1 … r6 between the pair crossings, the three steps of ρ, then r6ᵐ⁻¹ … r1ᵐ⁻¹ and `(cyclicShiftMirrorFrame₀ S S' R R')⁻¹`. -/
def cyclicShiftViaLowerHeadX₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      cyclicShiftMirrorOpenWord₀ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ assocInv S' (R ⊗ R') S ≫ assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ assocInv S' R' (S ⊗ R) ≫ assocInv (S' ⊗ R') S R ≫ ((braid S' R' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ (assoc R' S' S ⊗ₘ 𝟙 R) ≫ ((𝟙 R' ⊗ₘ braid S' S) ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ assocInv R' (S ⊗ S') R ≫ (assocInv R' S S' ⊗ₘ 𝟙 R) ≫ assoc (R' ⊗ S) S' R) (cyclicShiftMirrorPiSteps R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorN1Path R R' S S') (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid R S')) ≫ (𝟙 S ⊗ₘ assocInv R' S' R) ≫ assocInv S (R' ⊗ S') R ≫ ((𝟙 S ⊗ₘ braid R' S') ⊗ₘ 𝟙 R) ≫ (assocInv S S' R' ⊗ₘ 𝟙 R) ≫ ((braid S S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₀Step1 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₀Step2 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₀Step3 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₀Step4 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₀Step5 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftViaLowerHeadS6 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerHeadRho₁ R R' S S' ≪⊗≫
    cyclicShiftMirrorRhoStep₂ R R' S S' ≪⊗≫
    cyclicShiftViaLowerHeadRho₃ R R' S S' ≪⊗≫
    (cyclicShiftViaLowerHeadS6m S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₀Step5 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₀Step4 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₀Step3 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₀Step2 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₀Step1 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorFrame₀ S S' R R').symm ≪⊗≫
    Iso.refl _

/-- The head path of (u6) — the body of `thetaMirrorViaLowerHeadPath R R' S S'` (module `…CyclicShiftMirrorViaLower.Head`, which imports the
parts and so cannot be cited here) with the lower kit's reduction written as its six steps, ρ as its three steps, and the seven letters of
the mirror minimal word `cyclicShiftMirrorMinWord S S' R R'` written out in its type: the opened `π_{R,S}` under the opened block crossing,
the path of `N1⁻¹`, r1 … r6 between the pair crossings, ρ. -/
def cyclicShiftViaLowerHeadPath (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
      (cyclicShiftMirrorPiSteps R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorN1Path R R' S S')
      (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftReduce₀Step1 R R' S S' ≪≫ cyclicShiftReduce₀Step2 R R' S S' ≪≫ cyclicShiftReduce₀Step3 R R' S S' ≪≫ cyclicShiftReduce₀Step4 R R' S S' ≪≫ cyclicShiftReduce₀Step5 R R' S S' ≪≫ cyclicShiftViaLowerHeadS6 R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫
    (cyclicShiftViaLowerHeadRho₁ R R' S S' ≪≫ cyclicShiftMirrorRhoStep₂ R R' S S' ≪≫ cyclicShiftViaLowerHeadRho₃ R R' S S')

end BraidedMonoidalBicategory
end Cattrace
