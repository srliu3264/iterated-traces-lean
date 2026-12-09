import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Defs
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.N1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Header

/-!
# (u6), the head half (L): the path through the lower kit is the mirror kit's canonical reduction

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 5 of its proof (G1 hand UA, 2026-12-02;
definition `thetaMirrorViaLowerHead` by G4 hand TR2, text unchanged; derivation: `lean/.sandbox/G1/direct_plans/U6/P0.md` §3,
`out/P0_L_cc.out`).
Letters as in `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: the lower kit (`Weak/CyclicShiftSyllepsisMate`) at
`(R, R', S, S')`, the mirror kit (`Weak/CyclicShiftMirrorSyllepsisMate`) at `(S, S', R, R')`; `PRE = braid S' R ⊗ₘ braid R' S`,
`SUF = braid S' S ⊗ₘ braid R' R`; in crossing words `XY` is `braid X Y`, `YB`/`YBi` a Yang–Baxter cell and its inverse, `K`/`U` a syllepsis
and its inverse in a slot, `F` an interchange of two disjoint crossings.

* `thetaMirrorViaLowerHead R R' S S' : cyclicShiftMirrorOpenWord₀ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R'` (TR2) — the opened
  `π_{R,S}` under the opened block crossing, `N1⁻¹` between the opened block crossings, `cyclicShiftReduce₀ R R' S S'` between `PRE`
  and `SUF`, `ρ`.
* `thetaMirrorViaLowerHeadPath` — the same with `cyclicShiftMirrorN1Path` for `cyclicShiftMirrorN1Open`: every factor is an explicit
  chain of landed cells (`cyclicShiftMirrorPiStep₁…₅`; `blockUnitMerge`, `blockBraidSlideSndPath`, `blockBraidDressing`,
  `blockBraidSlideFstPath`, `unitBlockMerge`; `cyclicShiftReduce₀Step1…6`; `cyclicShiftMirrorRhoStep₁,₂,₃`).
* `thetaMirrorViaLowerHeadPath_eq_reduce₀` — (L): it is `cyclicShiftMirrorReduce₀ S S' R R'` (proved in the part modules
  `Headaa` … `Header` of this directory, G1 hand UL: `viaLowerHead_path_eq_reduce₀`).
* `thetaMirrorViaLowerHead_eq_reduce₀` — the same for TR2's definition, by `cyclicShiftMirrorN1Open_eq_path`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The head half of (u6)**, a path from the mirror kit's opened word of `b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S}` to its minimal word: the opened
`π_{R,S}` under the opened block crossing; `N1⁻¹` between the opened block crossings; the lower kit's reduction
`cyclicShiftReduce₀ R R' S S'` between the pair crossings; `ρ`. -/
def thetaMirrorViaLowerHead (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
      (cyclicShiftMirrorPiSteps R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorN1Open R R' S S')
      (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftReduce₀ R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫
    cyclicShiftMirrorRho R R' S S'

/-- The head half of (u6) as an explicit chain: `thetaMirrorViaLowerHead` with the path `cyclicShiftMirrorN1Path` in the place of
`cyclicShiftMirrorN1Open`. In crossing words, from `W0m = RR' RS S'R' S'S | R'S R'S' R'R` (the mirror kit's
`cyclicShiftMirrorOpenWord₀ S S' R R'`): π `U(S',R)`, `U(S,S')`; N1⁻¹ `YB(S';R',S)`, `YB(R;R',S)`, `F`, `YBi(S';R,R')`, `YBi(S';R,S)`;
`cyclicShiftReduce₀ R R' S S'` `YBi(R;S',R')`, `K(S',R')`, `YBi(R;S',S)`, `F`, `K(S',S)`; ρ `K(S',R)`, `K(R,R')` — to `MINm = R'S RS S'S`. -/
def thetaMirrorViaLowerHeadPath (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
      (cyclicShiftMirrorPiSteps R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorN1Path R R' S S')
      (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftReduce₀ R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫
    cyclicShiftMirrorRho R R' S S'

/-- **(L), the head half of (u6).** The path `π_{R,S}`, `N1⁻¹`, `cyclicShiftReduce₀ R R' S S'`, `ρ` on the opened words equals the mirror
kit's canonical reduction `cyclicShiftMirrorReduce₀ S S' R R'` (r1ᵐ … r6ᵐ: `YB(S';R',S)`, `K(S',R')`, `YB(R;R',S)`, `F`, `K(R,R')`, frame).

**Source.** The agents' statement (G4 hand TR2 from G1's fit notes; G1's P0, `lean/.sandbox/G1/direct_plans/U6/P0.md` §3, replayed in
the crossing-word model, `out/P0_L_cc.out`). Axioms used, through landed bricks: the sylleptic structure, Breen's axiom, and the
symmetry axiom once (`syllepsis_symmetry`, at the pair `{S, S'}`).

**Proof (complete, in words).** Both sides are chains of landed cells from `cyclicShiftMirrorOpenWord₀ S S' R R'` to
`cyclicShiftMirrorMinWord S S' R R'`. Unfold the left side to its cells (the five steps of π, the cells of `cyclicShiftMirrorN1Path`
with the two slide paths and the dressing, the six steps of `cyclicShiftReduce₀ R R' S S'`, the three steps of ρ) and bring it, by
exchanges of independent cells (whisker exchange; 25 elementary exchanges, all between whole blocks: N1 past π, the reduction past π
and N1, ρ past the reduction, N1 and π), to the order: the two cells of the passing `b_{R',S}` first, then the rest. Then, in this
order: (L1) the interchange of the two factors of `PRE` at the end of N1 (`unitBlockMerge (b_{S',R}) (b_{R',S})`) and the one at the
start of ρ (`(unitBlockMerge (b_{S',R}) (b_{R',S}))⁻¹` in `cyclicShiftMirrorRhoStep₁`) cancel. (L2) The zigzag of the symmetry axiom at
the crossing `S'×S` in the slot `(− ⊗ R') ⊗ R` (BrickSyllepsisZigzag, `syllepsis_zigzag_after…`): π's un-kill `ν_{S,S'}⁻¹`
(`cyclicShiftMirrorPiStep₅`) followed by the kill `ν_{S',S}` of r5 (`cyclicShiftReduce₀Step5`) of the ORIGINAL `S'×S` with the new
`S×S'` is the identity — the one use of the symmetry axiom. (L3) The kill through a far move (BrickKillInterchange,
`braid_kill_through_interchange_right_eq R R' S' S`): the tensorator of π's step 5 (`blockUnitMerge (b_{S',S}) (b_{R',R})`) followed by the
second interchange of ρ (`(unitBlockMerge (b_{S',S}) (b_{R',R}))⁻¹` in `cyclicShiftMirrorRhoStep₂`) is the far move
`braidInterchange S' R' S R` (`braidInterchange_eq_blockInterchange_symm`); this far move followed by ρ's kill `ν_{R,R'}` in the slot
`(S' ⊗ S) ⊗ −` is `(braidInterchange S' R S R')⁻¹` followed by the kill in the slot `(S ⊗ S') ⊗ −`; the far move cancels r4
(`braidInterchange`, `cyclicShiftReduce₀Step4`) and the kill is r5ᵐ's — a brick, not a cancellation.
(L4) The kill through the Yang–Baxter (BrickKillYangBaxterTransport, `braid_kill_through_yangBaxter_eq_tensorLeft S …` at
`(X, Y, Z) = (S', R, R')`, read with `ν⁻¹`): π's un-kill `ν_{S',R}⁻¹` (`cyclicShiftMirrorPiStep₂`) followed by N1's cell
`(breenFramedIsoMirror S' R R')⁻¹` (d4 of `blockBraidSlideFstPath S' R S R'`) is `ν_{S',R}⁻¹` above followed by
`breenFramedIsoMirror R S' R'`. (L5) That cell cancels r1 = `(breenFramedIsoMirror R S' R').symm` (`cyclicShiftReduce₀Step1`). (L6)
The kill through the Yang–Baxter (`…_eq_tensorRight … R'` at `(S', R, S)`): r3 = `(breenFramedIsoMirror R S' S).symm`
(`cyclicShiftReduce₀Step3`) followed by ρ's kill `ν_{S',R}` (`cyclicShiftMirrorRhoStep₁`) is `breenFramedIsoMirror S' R S` followed by
`ν_{S',R}`. (L7) That cell cancels N1's `(breenFramedIsoMirror S' R S)⁻¹` (d9 of `blockBraidSlideFstPath S' R S R'`). (L8)
`ν_{S',R}⁻¹` cancels `ν_{S',R}`. What is left are N1's two cells of the passing `b_{R',S}` — `(breenFramedIsoMirrorR S' R' S)⁻¹` under
`− ⊗ R` and `(breenFramedIsoMirrorR R R' S)⁻¹` under `S' ⊗ −` (c5, c9 of `blockBraidSlideSndPath S' R R' S`): the cells of r1ᵐ and r3ᵐ —,
r2's kill `ν_{S',R'}` (r2ᵐ's), the interchange of the dressing (r4ᵐ's `(braidInterchange …).symm`), ρ's kill `ν_{R,R'}` (r5ᵐ's), and
frame cells: units and counits of `a`, naturality squares of `a`, `a•` at crossings, tensorators, unit constraints and pentagon mates
(the lower kit's frames A, B, C of `cyclicShiftReduce₀`; π's and ρ's `cyclicShiftPentR0/R3`; `pentVar₄`, `pentRev`, `pentVar₁Mirror`,
`pentVar₂`, `pentagonator` of the slide paths; `pentVar₁`, `pentVar₂` of the dressing) against the mirror kit's
(`cyclicShiftMirrorFrame₀`, `cyclicShiftMirrorFrameA/B/C`: `pentVar₂Mirror`, `pentVar₁Mirror`, `pentVar₃Mirror`, `pentRev`,
`pentagonator`). The frame cells are compared in Cayley normal form (as in Region6fT21): exchanges, inverse pairs, zigzags of
`a ⊣ a•` (AssocEquivTriangles), `assocNat`/`assocInvNat` squares of one letter as mates, and the pentagon mates unfolded to the
pentagonator; one exchange brings r2ᵐ's kill before r3ᵐ's cell.

**As formalised** (part modules `Headaa` … `Header`, written by a chain engine; each step a definition on explicit words or an
equation by coherence, one whisker exchange or one cited equation). The chain `cyclicShiftViaLowerHeadX₀` = (this path) followed by
`(cyclicShiftMirrorReduce₀ S S' R R')⁻¹` on `cyclicShiftMirrorOpenWord₀ S S' R R'` (261 primitive cells; the Yang–Baxter cells atoms) is
reduced to the identity. The kills meet the bricks through the slot lemmas, in this order: (L1) by cancellation; (L3) as above, then
r5ᵐ's nested kill by `whiskerLeftEquivCounit_block_assoc_eq S S' (syllepsis R R')`; (L2) after r5's nested kill is moved to the slot
`− ⊗ (R' ⊗ R)` (`whiskerRightEquivCounit_block_assocInv_eq R R' (syllepsis S' S)`), by `syllepsis_zigzag_after_whiskerRight_eq_refl
S' S (R' ⊗ R)`; (L4), (L5) after π's un-kill is moved to the slot `S ⊗ (R' ⊗ −)` (`whiskerLeftEquivCounit_block_assoc_eq S R'
(syllepsis S' R)`), by `braid_kill_through_yangBaxter_eq_tensorLeft S S' R R'` inverted; (L6), (L7) read from the un-kill's side:
`whiskerEquivCounit_mid_eq S (syllepsis S' R) R'`, then `braid_kill_through_yangBaxter_eq_tensorRight S' R S R'` inverted; (L8) after
ρ's kill is moved to the slot `(− ⊗ S) ⊗ R'` (`whiskerRightEquivCounit_block_assocInv_eq R' S (syllepsis S' R)`); r2's kill becomes
r2ᵐ's by `whiskerEquivCounit_mid_assocInv_iso_eq S (syllepsis S' R') R`. The end junction closes by exchanges, inverse pairs and the
triangle identities after five naturality squares of `a•` are read as mates (`assocInvNat_symm_eq_vmate_weak`). -/
theorem thetaMirrorViaLowerHeadPath_eq_reduce₀ (R R' S S' : B) :
    thetaMirrorViaLowerHeadPath R R' S S' = cyclicShiftMirrorReduce₀ S S' R R' := by
  exact viaLowerHead_path_eq_reduce₀ R R' S S'

/-- (L) for TR2's definition: `thetaMirrorViaLowerHead R R' S S' = cyclicShiftMirrorReduce₀ S S' R R'`, from
`thetaMirrorViaLowerHeadPath_eq_reduce₀` by `cyclicShiftMirrorN1Open_eq_path` (the two definitions differ in the N1 factor only). -/
theorem thetaMirrorViaLowerHead_eq_reduce₀ (R R' S S' : B) :
    thetaMirrorViaLowerHead R R' S S' = cyclicShiftMirrorReduce₀ S S' R R' := by
  rw [← thetaMirrorViaLowerHeadPath_eq_reduce₀]
  unfold thetaMirrorViaLowerHead thetaMirrorViaLowerHeadPath
  rw [cyclicShiftMirrorN1Open_eq_path]

end BraidedMonoidalBicategory

end Cattrace
