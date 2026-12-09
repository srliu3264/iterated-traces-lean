import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Defs
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.N2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3d2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.DemateTransparency
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR4
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillRYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickSyllepsisZigzag
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20f
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5cSL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5cSL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillSlotMidAssocInvIso

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction — by one run of the chain engine — part 1

Part module of DAG node `lem_cyclic_shift_mirror_via_lower_tail_weak` (step 6 of the proof of (u6), `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`; G1 hand UR, 2026-12-02; statement by hand UA, module `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail`; method and chain engine of hand CR, lower Region6fT23–T27). The chain `cyclicShiftViaLowerTailX₀` = (the tail path: `π_{S,R}`, the path of `N2`, the lower kit's s1 … s6 between the pair crossings, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself, is reduced to the identity. Every frame is opened into primitive cells (units and counits of `a ⊣ a•` and their whiskerings, pentagonators, naturality cells of `a` and `a•`, unit constraints, tensorator merges); the Yang–Baxter cells `breenFramedIsoMirror`, `breenFramedIsoMirrorR` stay atoms. The rules, each a landed equation applied to cells made consecutive by exchanges of cells on disjoint letters (`whiskerIso_exchange_left_right`): **BRK-K′** backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S`: s1's cell with s2's kill of `ν_{S',R'}`), SL-L in its `a` form (`whiskerLeftEquivCounit_block_assoc_eq S' R (syllepsis S R')`: s5's kill as a block kill), **BRK-N** (`braid_kill_through_interchange_right_eq S R' R S'`: s4's far move), SL-R in its `a•` form (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`, mirror Region6f5cSL: s5ᵐ's kill against ρ's), **BRK-KK** (`syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`: π's un-kill `ν_{R',S}⁻¹` with the kill `ν_{S,R'}` — the one use of the symmetry axiom), SL-L (`whiskerLeftEquivCounit_nested_eq S' S (syllepsis R R')`), **BRK-K** along `S' ⊗ −` (`braid_kill_through_yangBaxter_eq_tensorLeft S' R R' S`: s3's cell), SL-mid (`whiskerEquivCounit_mid_eq S' (syllepsis R R') S`), **BRK-K** along `− ⊗ S` (`braid_kill_through_yangBaxter_eq_tensorRight R R' S' S`), SL-R (`whiskerRightEquivCounit_nested_eq (syllepsis R R') S' S`: π's un-kill `ν_{R,R'}⁻¹`), SL-mid in its `a•` form (`whiskerEquivCounit_mid_assocInv_iso_eq R (syllepsis S' R') S`), **BRK-K′ᵐ** (`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`: N2's cell of `b_{S',S}` passing `R'` against s1ᵐ's), the far move of s4ᵐ as two tensorator merges (`viaLowerTail_farMove`). Everything else — the far moves of the dressing and of BRK-N, the Yang–Baxter cells of N2 against those of the bricks, s3ᵐ's cell against N2's, the kills against the un-kills, and all frames (the end junction) — is the cancellation of inverse pairs brought together by exchanges and by the triangle identities of `a ⊣ a•` (naturality cells of `a•` read as vertical mates of `a`'s where the two meet), found by the automatic reducer. Every step is a named equation between explicit chains; operations are performed in the deepest sub-chain that contains their cells and lifted by rewriting. Written by the chain engine (`local/lsptree/Scratch/G1/UR/eng/gen_tr.py`).

This module:
* copies with the letters of the minimal words written out in their types (the defs `cyclicShiftMinWord`, `cyclicShiftMirrorMinWord` are opaque to `simp` and to the coherence instances): `cyclicShiftViaLowerTailS6` (the lower s6), `cyclicShiftViaLowerTailS6m` (the mirror s6ᵐ), `cyclicShiftViaLowerTailRho₁`, `cyclicShiftViaLowerTailRho₃` (steps 1, 3 of ρ); each equals its original by `rfl`
* the chain `cyclicShiftViaLowerTailX₀` = (the path `π_{S,R}`, `N2`, s1 … s6, ρ) followed by `(Frame₅ᵐ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ)⁻¹`, on the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'`; `viaLowerTail_steps_eq`

Continued in Tailab.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `cyclicShiftReduce₅Step6` (s6 of the lower kit) with the seven letters of `cyclicShiftMinWord` written out in its type; the same chain. -/
def cyclicShiftViaLowerTailS6 (R R' S S' : B) :
    cyclicShiftWord₅₅ R R' S S' ≅
      (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R'))) (whiskerRightIso (pentRev S' S R' R) (assoc (S' ⊗ S) R' R)) ≪⊗≫ whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) (assocCounit (S' ⊗ S) R' R) ≪⊗≫ Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))

theorem reduce₅Step6_eq_viaLowerTailS6 (R R' S S' : B) : cyclicShiftReduce₅Step6 R R' S S' = cyclicShiftViaLowerTailS6 R R' S S' := rfl

/-- `cyclicShiftMirrorReduce₅Step6` (s6ᵐ of the mirror kit) with the seven letters of `cyclicShiftMirrorMinWord` written out in its type; the same chain. -/
def cyclicShiftViaLowerTailS6m (R R' S S' : B) :
    cyclicShiftMirrorWord₅₅ R R' S S' ≅
      (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫ Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')

theorem mirrorReduce₅Step6_eq_viaLowerTailS6m (R R' S S' : B) : cyclicShiftMirrorReduce₅Step6 R R' S S' = cyclicShiftViaLowerTailS6m R R' S S' := rfl

/-- `cyclicShiftMirrorRhoStep₁` (step 1 of ρ) with the seven letters of `cyclicShiftMinWord` written out in its source; the same chain. -/
def cyclicShiftViaLowerTailRho₁ (R R' S S' : B) :
    (braid S' R ⊗ₘ braid R' S) ≫ ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≫ (braid S' S ⊗ₘ braid R' R) ≅
      cyclicShiftMirrorRhoWord₁ R R' S S' :=
  Iso.refl ((braid S' R ⊗ₘ braid R' S) ≫ ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)) ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫ whiskerRightIso (unitBlockMerge (braid S' R) (braid R' S)).symm ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) (whiskerRightIso (whiskerRightEquivCounit (syllepsis S' R) (S ⊗ R')) (cyclicShiftMirrorRhoCore R R' S S' ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R) ≫ (braid S' S ⊗ₘ braid R' R))) ≪⊗≫ Iso.refl _

theorem mirrorRhoStep₁_eq_viaLowerTailRho₁ (R R' S S' : B) : cyclicShiftMirrorRhoStep₁ R R' S S' = cyclicShiftViaLowerTailRho₁ R R' S S' := rfl

/-- `cyclicShiftMirrorRhoStep₃` (step 3 of ρ) with the seven letters of `cyclicShiftMirrorMinWord S S' R R'` written out in its target; the same chain. -/
def cyclicShiftViaLowerTailRho₃ (R R' S S' : B) :
    cyclicShiftMirrorRhoWord₂ R R' S S' ≅
      (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (S' ⊗ R) ⊗ₘ braid R' S) (whiskerRightIso (cyclicShiftPentR3 S R S' R').symm ((𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫ whiskerLeftIso ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocNat (𝟙 S') (braid R S) (𝟙 R')).symm ((𝟙 S' ⊗ₘ assoc S R R') ≫ assocInv S' S (R ⊗ R') ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S' ≫ assoc S' (S ⊗ R) R') (whiskerRightIso (cyclicShiftPentR0 R' R S S') (braid S' S ⊗ₘ 𝟙 (R ⊗ R'))) ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S') (whiskerRightIso (assocUnit S' (S ⊗ R) R').symm ((assocInv S' S R ⊗ₘ 𝟙 R') ≫ assoc (S' ⊗ S) R R' ≫ (braid S' S ⊗ₘ 𝟙 (R ⊗ R')))) ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorRhoHead₃ R R' S S' ≫ (assocInv S' S R ⊗ₘ 𝟙 R')) (whiskerLeftIso (assoc (S' ⊗ S) R R') (tensorIdRight (braid S' S) R R').symm ≪≫ (assocNat (braid S' S) (𝟙 R) (𝟙 R')).symm) ≪⊗≫ Iso.refl ((𝟙 (S' ⊗ R) ⊗ₘ braid R' S) ≫ assocInv (S' ⊗ R) S R' ≫ (assoc S' R S ⊗ₘ 𝟙 R') ≫ ((𝟙 S' ⊗ₘ braid R S) ⊗ₘ 𝟙 R') ≫ (assocInv S' S R ⊗ₘ 𝟙 R') ≫ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R')

theorem mirrorRhoStep₃_eq_viaLowerTailRho₃ (R R' S S' : B) : cyclicShiftMirrorRhoStep₃ R R' S S' = cyclicShiftViaLowerTailRho₃ R R' S S' := rfl

/-- The tail path of (u6) followed by the inverse of the mirror kit's canonical reduction, as one chain from the mirror kit's opened word `cyclicShiftMirrorOpenWord₅ S S' R R'` to itself: `π_{S,R}` (`cyclicShiftMirrorPiSteps S S' R R'`), the path of `N2`, the lower kit's s1 … s6 between the pair crossings, the three steps of ρ, then s6ᵐ⁻¹ … s1ᵐ⁻¹ and `(cyclicShiftMirrorFrame₅ S S' R R')⁻¹`. -/
def cyclicShiftViaLowerTailX₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅
      cyclicShiftMirrorOpenWord₅ S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPiSteps S S' R R') (assoc R R' (S ⊗ S') ≫ (𝟙 R ⊗ₘ assocInv R' S S') ≫ assocInv R (R' ⊗ S) S' ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ (braid R' S ⊗ₘ 𝟙 S')) ≫ (𝟙 R ⊗ₘ assoc S R' S') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid R' S')) ≫ assocInv R S (S' ⊗ R') ≫ assocInv (R ⊗ S) S' R' ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc S R S' ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid R S') ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ (𝟙 S' ⊗ₘ braid S R')) ≫ (𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ ((𝟙 R ⊗ₘ braid S' R') ⊗ₘ 𝟙 S) ≫ (assocInv R R' S' ⊗ₘ 𝟙 S) ≫ ((braid R R' ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) (cyclicShiftMirrorN2Path R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₅Step1 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₅Step2 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₅Step3 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₅Step4 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftReduce₅Step5 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S)) (whiskerRightIso (cyclicShiftViaLowerTailS6 R R' S S') ((braid S' S ⊗ₘ braid R' R))) ≪⊗≫
    cyclicShiftViaLowerTailRho₁ R R' S S' ≪⊗≫
    cyclicShiftMirrorRhoStep₂ R R' S S' ≪⊗≫
    cyclicShiftViaLowerTailRho₃ R R' S S' ≪⊗≫
    (cyclicShiftViaLowerTailS6m S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₅Step5 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₅Step4 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₅Step3 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₅Step2 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorReduce₅Step1 S S' R R').symm ≪⊗≫
    (cyclicShiftMirrorFrame₅ S S' R R').symm ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
