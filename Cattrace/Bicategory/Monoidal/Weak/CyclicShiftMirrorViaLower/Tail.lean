import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Defs
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.N2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tailgb

/-!
# (u6), the tail half (R): the path through the lower kit is the mirror kit's canonical reduction

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 6 of its proof (G1 hand UA, 2026-12-02;
definition `thetaMirrorViaLowerTail` by G4 hand TR2, text unchanged; derivation: `lean/.sandbox/G1/direct_plans/U6/P0.md` §3,
`out/P0_R_cc.out`).
Letters as in `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: the lower kit (`Weak/CyclicShiftSyllepsisMate`) at
`(R, R', S, S')`, the mirror kit (`Weak/CyclicShiftMirrorSyllepsisMate`) at `(S, S', R, R')`; `PRE = braid S' R ⊗ₘ braid R' S`,
`SUF = braid S' S ⊗ₘ braid R' R`; in crossing words `XY` is `braid X Y`, `YB`/`YBi` a Yang–Baxter cell and its inverse, `K`/`U` a syllepsis
and its inverse in a slot, `F` an interchange of two disjoint crossings.

* `thetaMirrorViaLowerTail R R' S S' : cyclicShiftMirrorOpenWord₅ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R'` (TR2) — the opened
  `π_{S,R}` before the opened block crossing, `N2` between the opened block crossings, `cyclicShiftReduce₅ R R' S S'` between `PRE` and
  `SUF`, `ρ`.
* `thetaMirrorViaLowerTailPath` — the same with `cyclicShiftMirrorN2Path` for `cyclicShiftMirrorN2Open`: every factor is an explicit
  chain of landed cells.
* `thetaMirrorViaLowerTailPath_eq_reduce₅` — (R): it is `cyclicShiftMirrorReduce₅ S S' R R'` (proved by one run of the chain engine: part
  modules `Tailaa` … `Tailgb` of this directory, last theorem `thetaMirrorViaLowerTailPath_chain_eq_reduce₅`).
* `thetaMirrorViaLowerTail_eq_reduce₅` — the same for TR2's definition, by `cyclicShiftMirrorN2Open_eq_path`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The tail half of (u6)**, a path from the mirror kit's opened word of `P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}` to its minimal word: the opened
`π_{S,R}` before the opened block crossing; `N2` between the opened block crossings; the lower kit's reduction
`cyclicShiftReduce₅ R R' S S'` between the pair crossings; `ρ`. -/
def thetaMirrorViaLowerTail (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPiSteps S S' R R')
      (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (cyclicShiftMirrorN2Open R R' S S') ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftReduce₅ R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫
    cyclicShiftMirrorRho R R' S S'

/-- The tail half of (u6) as an explicit chain: `thetaMirrorViaLowerTail` with the path `cyclicShiftMirrorN2Path` in the place of
`cyclicShiftMirrorN2Open`. In crossing words, from `W5m = S'R S'R' S'S | R'S R'S' RS RS'` (the mirror kit's
`cyclicShiftMirrorOpenWord₅ S S' R R'`): π `U(R',S)`, `U(R,R')`; N2 `YBi(R';S',S)`, `YBi(R;S',S)`, `F`, `YB(R';R,S')`, `YB(R';R,S)`;
`cyclicShiftReduce₅ R R' S S'` `YBi(R;S',R')`, `K(S',R')`, `YB(R;R',S)`, `F`, `K(S,R')`; ρ `K(S',R)`, `K(R,R')` — to `MINm = R'S RS S'S`. -/
def thetaMirrorViaLowerTailPath (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ S S' R R' ≅ cyclicShiftMirrorMinWord S S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorPiSteps S S' R R')
      (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≪⊗≫
    whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
      (cyclicShiftMirrorN2Path R R' S S') ≪⊗≫
    whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
      (whiskerRightIso (cyclicShiftReduce₅ R R' S S') (braid S' S ⊗ₘ braid R' R)) ≪≫
    cyclicShiftMirrorRho R R' S S'

/-- **(R), the tail half of (u6).** The path `π_{S,R}`, `N2`, `cyclicShiftReduce₅ R R' S S'`, `ρ` on the opened words equals the mirror kit's
canonical reduction `cyclicShiftMirrorReduce₅ S S' R R'` (s1ᵐ … s6ᵐ: `YB(S';R',S)`, `K(S',R')`, `YBi(R;S',S)`, `F`, `K(S',R)`, frame).

**Source.** The agents' statement (G4 hand TR2 from G1's fit notes; G1's P0, `lean/.sandbox/G1/direct_plans/U6/P0.md` §3, replayed in
the crossing-word model, `out/P0_R_cc.out`). Axioms used, through landed bricks: the sylleptic structure, Breen's axiom, and the
symmetry axiom once (`syllepsis_symmetry`, at the pair `{S, R'}`).

**Proof (complete, in words).** Both sides are chains of landed cells from `cyclicShiftMirrorOpenWord₅ S S' R R'` to
`cyclicShiftMirrorMinWord S S' R R'`. The chain `left ≪≫ right⁻¹` — the five steps of `π_{S,R}`, the cells of `cyclicShiftMirrorN2Path`, the
six steps of `cyclicShiftReduce₅ R R' S S'`, the three steps of ρ, then the steps of `cyclicShiftMirrorReduce₅ S S' R R'` inverted — is opened
into its primitive cells (215; the Yang–Baxter cells stay atoms) and reduced to the identity in the part modules `Tailaa` … `Tailgb` of this
directory (`thetaMirrorViaLowerTailPath_chain_eq_reduce₅`): by exchanges of cells on disjoint letters, cancellation of inverse pairs, the
triangle identities of `a ⊣ a•`, and the following landed equations, in this order. (1) The second chirality of the kill through the
Yang–Baxter, read backwards (`braid_kill_through_yangBaxter_second_eq_tensorRight … S` at `(R, R', S')`): s1 = `(breenFramedIsoMirror R S' R').symm`
(`cyclicShiftReduce₅Step1`) followed by s2's kill `ν_{S',R'}` is `breenFramedIsoMirror R R' S'` followed by the kill in the slot `(R ⊗ −) ⊗ S`.
(2) s5's kill `ν_{S,R'}` (`cyclicShiftReduce₅Step5`) is a block kill (`whiskerLeftEquivCounit_block_assoc_eq`), and the kill through an
interchange (BrickKillInterchange, `braid_kill_through_interchange_right_eq` at `(P, Q, C, D) = (S, R', R, S')`) carries it through s4's
interchange (`cyclicShiftReduce₅Step4`); the new interchange cancels the one of the dressing of N2. (3) s5ᵐ's kill `ν_{S',R}` is ρ's block
kill (`cyclicShiftMirrorRhoStep₁`; `whiskerRightEquivCounit_block_assocInv_eq`) and cancels it. (4) The zigzag of the symmetry axiom at the
crossing `R'×S` (BrickSyllepsisZigzag, `syllepsis_zigzag_before_whiskerLeft_eq_refl (R ⊗ S') R' S`): π's un-kill `ν_{R',S}⁻¹` (step 2 of
`π_{S,R}`) in front of the crossing `b_{R',S}` and the kill `ν_{S,R'}` of the new `b_{S,R'}` with that ORIGINAL crossing are the identity — the
one use of the symmetry axiom. (5) ρ's kill `ν_{R,R'}` (`cyclicShiftMirrorRhoStep₂`) is a nested kill in the slot `S' ⊗ (S ⊗ −)`
(`whiskerLeftEquivCounit_nested_eq`); the kill through the Yang–Baxter (BrickKillYangBaxterTransport,
`braid_kill_through_yangBaxter_eq_tensorLeft S' …` at `(R, R', S)`) turns s3 = `breenFramedIsoMirror R R' S` (`cyclicShiftReduce₅Step3`)
followed by it into `(breenFramedIsoMirror R' R S)⁻¹` followed by the kill in the slot `S' ⊗ (− ⊗ S)`; the new cell cancels N2's cell
`breenFramedIsoMirror R' R S` (d4 of `(blockBraidSlideFstPath R' R S' S)⁻¹`). (6) That kill is moved to the slot `(S' ⊗ −) ⊗ S`
(`whiskerEquivCounit_mid_eq`); the kill through the Yang–Baxter (`…_eq_tensorRight … S` at `(R, R', S')`) turns the cell of (1) followed by
it into `(breenFramedIsoMirror R' R S')⁻¹` followed by the kill in the slot `(− ⊗ S') ⊗ S`; the new cell cancels N2's cell
`breenFramedIsoMirror R' R S'` (d9), and the kill cancels π's un-kill `ν_{R,R'}⁻¹` (step 5 of `π_{S,R}`; `whiskerRightEquivCounit_nested_eq`).
(7) The kill `ν_{S',R'}` of (1) is moved to the slot `R ⊗ (− ⊗ S)` (`whiskerEquivCounit_mid_assocInv_iso_eq`), and the kill through the
Yang–Baxter at `(S', R', S)` in the slot `R ⊗ −`, in the mirror family (BrickKillRYangBaxterTransport,
`braid_killR_through_yangBaxter_second_eq_tensorLeft S S' R' R`), turns N2's cell `breenFramedIsoMirrorR R' S' S` of `b_{S',S}` passing `R'`
(c9 of `(blockBraidSlideSndPath R R' S' S)⁻¹`) followed by it into s1ᵐ's cell `(breenFramedIsoMirrorR S' R' S)⁻¹` followed by s2ᵐ's kill.
(8) s4ᵐ's interchange is the two tensorators of π's step 2 and ρ's step 1 (`braidInterchange_eq_blockInterchange_symm`), and s3ᵐ's cell is
N2's cell `breenFramedIsoMirrorR R S' S` of `b_{S',S}` passing `R` (c5). What is left are frame cells (the lower kit's frames D, E, F of
`cyclicShiftReduce₅`, π's and ρ's pentagon mates, those of the slide paths and of the dressing, against the mirror kit's Frame₅ᵐ and its
frames Dᵐ, Eᵐ, Fᵐ): they cancel in pairs, the naturality cells of `a•` read as vertical mates of `a`'s where the two meet. Against the plan
R1–R13 of `lean/.sandbox/G1/direct_plans/U6/P0.md` §3: R1, R2 need no brick (N2's last tensorator `unitBlockMerge (b_{S',S}) (b_{R',R})` and
ρ's are the same cell and cancel), and the Yang–Baxter cell of R6 is not cancelled against R5's (R7): it is the cell that R5's brick
consumes. -/
theorem thetaMirrorViaLowerTailPath_eq_reduce₅ (R R' S S' : B) :
    thetaMirrorViaLowerTailPath R R' S S' = cyclicShiftMirrorReduce₅ S S' R R' := by
  exact thetaMirrorViaLowerTailPath_chain_eq_reduce₅ R R' S S'

/-- (R) for TR2's definition: `thetaMirrorViaLowerTail R R' S S' = cyclicShiftMirrorReduce₅ S S' R R'`, from
`thetaMirrorViaLowerTailPath_eq_reduce₅` by `cyclicShiftMirrorN2Open_eq_path` (the two definitions differ in the N2 factor only). -/
theorem thetaMirrorViaLowerTail_eq_reduce₅ (R R' S S' : B) :
    thetaMirrorViaLowerTail R R' S S' = cyclicShiftMirrorReduce₅ S S' R R' := by
  rw [← thetaMirrorViaLowerTailPath_eq_reduce₅]
  unfold thetaMirrorViaLowerTail thetaMirrorViaLowerTailPath
  rw [cyclicShiftMirrorN2Open_eq_path]

end BraidedMonoidalBicategory

end Cattrace
