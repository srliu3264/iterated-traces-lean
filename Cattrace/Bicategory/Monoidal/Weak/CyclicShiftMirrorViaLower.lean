import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Assembly
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT28L
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT28R

/-!
# The mirror cyclic-shift comparison `Θ^{mir}_{R,S}` is the lower one `Θ_{S,R}` between the braidings of the pairs

DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6) of the direct route for the weak big square, hand GS's
`BYPASS_PLAN.md` §6). Statement and definitions: G4 hand TR2, 2026-12-02, typed from G1's fit notes (π is a DEFINED path of named steps
from landed cells; the claim stands in form (A): the lower cell at the EXCHANGED indices, no `vmate`; binder
`[SymmetricMonoidalBicategoryWeak B]`; namespace `Cattrace.BraidedMonoidalBicategory`). Proof: G1 (the steps are in the docstring of
`cyclicShiftMirrorBraid_eq_viaLower`).

Letters (`CyclicShiftBraiding`, `CyclicShiftBraidingMirror`): `P_{R,S} = cyclicShift R R' S S' : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (R' ⊗ R) ⊗ (S' ⊗ S)`,
`P^{mir}_{R,S} = cyclicShiftMirror R R' S S' : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R ⊗ R')`,
`Θ_{R,S} = cyclicShiftBraid R R' S S' : b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}`,
`Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S' : b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ≅ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}`.
The definitions — π (`cyclicShiftMirrorAsBraided`, its words and five steps) and the right-hand side `thetaMirrorViaLower` — are in
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Basic`, which the part modules of the proof import; this module holds
the theorem.

## π, the comparison of the two cyclic shifts (`cyclicShiftMirrorAsBraided`)

`π_{R,S} : P^{mir}_{R,S} ≅ (b_{R',S} ⊗ b_{S',R}) ⊙ P_{S,R} ⊙ (b_{S',S} ⊗ b_{R',R})`. In strands (the word `(R', S, S', R)`): the source crosses
`R'×S · R'×S' · R'×R`; the target is the same word with two inverse pairs inserted in place, `R'×S · [S'×R  R×S'] · R'×S' · [S×S'  S'×S] · R'×R`.
No Yang–Baxter move, no triangle, no hexagon outside the two landed openings. The path:

* open `P^{mir}_{R,S}`: `cyclicShiftMirrorFramedLast R R' S S'`, then `strandBlockOpenNested R' S S' R` (the opening
  `cyclicShiftMirrorOpen₀ S S' R R'` uses) — the word `cyclicShiftMirrorPiWord₀ = a•_{R'⊗S,S',R} ⊙ strandBlockWord R' S S' R ⊙ a•_{S,S',R⊗R'}`;
* `cyclicShiftMirrorPiStep₁` (frame): the naturality of `a•` at `(b_{R',S}, U_{S'}, U_R)` with the unit constraint, and the pentagon mate
  `cyclicShiftPentR3 S' R' S R` — `b_{R',S}` stands first, on the pair `R' ⊗ S`;
* `cyclicShiftMirrorPiStep₂` (un-kill, gather, frame): `ν_{S',R}⁻¹` in its slot `(S ⊗ R') ⊗ −`, the tensorator merging `b_{R',S}` and
  `b_{S',R}` into `b_{R',S} ⊗ b_{S',R}`, the naturality of `a` at `(U_S, U_{R'}, b_{R,S'})` with the unit constraint;
* `cyclicShiftMirrorPiStep₃` (frame): the counit of `a_{S,S'⊗R',R}` inverted and the naturality of `a•` at `(U_S, b_{R',S'}, U_R)` — the middle
  crossing `R'×S'` carried from the bracketing `S ⊗ ((R' ⊗ S') ⊗ R)` to `(S ⊗ (R' ⊗ S')) ⊗ R`;
* `cyclicShiftMirrorPiStep₄` (frame): the naturality of `a•` at `(U_S, U_{S'}, b_{R',R})` with the unit constraint, the pentagon mate
  `cyclicShiftPentR0 R R' S' S`, the unit of `a_{S,S'⊗R',R}` inverted;
* `cyclicShiftMirrorPiStep₅` (un-kill, gather, frame): `ν_{S,S'}⁻¹` in its slot `− ⊗ (R' ⊗ R)`, the tensorator merging `b_{S',S}` and `b_{R',R}`,
  the naturality of `a` at `(b_{S,S'}, U_{R'}, U_R)` with the unit constraint — the word
  `cyclicShiftMirrorPiWord₅ = (b_{R',S} ⊗ b_{S',R}) ⊙ a_{S,R',R⊗S'} ⊙ blockStrandWord S R' R S' ⊙ a_{S'⊗S,R',R} ⊙ (b_{S',S} ⊗ b_{R',R})`;
* close `P_{S,R}`: `(blockStrandOpenNested S R' R S')⁻¹` (the opening `cyclicShiftOpen₀ R R' S S'` uses), then
  `(cyclicShiftFramedLast S S' R R')⁻¹` (`cyclicShiftMirrorPiClose`).

The steps 1, 3, 4 and the frame parts of 2, 5 are the ONE frame junction `J_π` of the fit notes (the associators of the mirror kit's
framed word against those of the lower kit's framed word under the two tensors of crossings): two pentagon mates, four naturalities of
`a`/`a•` at a crossing, one unit and one counit of `a`.
## The statement

`thetaMirrorViaLower R R' S S'` is the composite
`(b ◁ π_{R,S}) ; N1⁻¹ ; Θ_{S,R} ; N2⁻¹ ; (π_{S,R}⁻¹ ▷ b)`, and `cyclicShiftMirrorBraid_eq_viaLower : Θ^{mir}_{R,S} = thetaMirrorViaLower R R' S S'` is the claim (u6).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ### The statement (u6) -/

/-- **(u6)** (DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak`): the mirror cyclic-shift comparison is the lower one at the
exchanged indices, between the braidings of the pairs:
`Θ^{mir}_{R,S} = (b ◁ π_{R,S}) ; N1⁻¹ ; Θ_{S,R} ; N2⁻¹ ; (π_{S,R}⁻¹ ▷ b)` as 2-cells
`b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ⟹ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}`. Four 0-cells, no event.

**Source.** The agents' statement (G4 hands GS, TR2; G1 hand RS): hand GS's `lean/.sandbox/G4/gamma1_slot_eq_GS/BYPASS_PLAN.md` §6 (u6), hand
TR2's `U_CENSUS.md`, G1's `lean/.sandbox/G1/direct_plans/U6/FIT_NOTES.md`, `P0.md`, `NODE_FRAGMENT.md`. Not in Campbell–Ponto and not in Stay;
the axioms used are Stay's (`literature/stay-compact-closed-bicategories/src/ccb.tex`): the hexagon modifications and their modification
axiom (l. 1122–1180), the syllepsis with its two axioms (l. 1942–2087) and the symmetry axiom (l. 2088–2126), the shuffle axiom (2,2)
(l. 1508–1792).

**Proof** (the strand route; letters: the lower kit `Weak/CyclicShiftSyllepsisMate` at `(R, R', S, S')`, whose `Θ'` is
`cyclicShiftBraid S S' R R'`; the mirror kit `Weak/CyclicShiftMirrorSyllepsisMate` at `(S, S', R, R')`, whose `Θ'ᵐ` is
`cyclicShiftMirrorBraid R R' S S'`; `PRE = braid S' R ⊗ₘ braid R' S`, `SUF = braid S' S ⊗ₘ braid R' R`; a crossing word is read with `XY` for
`braid X Y`, `YB`/`YBi` for a Yang–Baxter cell, `K`/`U` for a syllepsis and its inverse in a slot, `F` for an interchange of two disjoint
crossings).

1. *Cut.* `cyclicShiftMirrorBraid R R' S S' = cyclicShiftMirrorBraidL R R' S S' ≪≫ (cyclicShiftMirrorBraidR R R' S S').symm` and
   `cyclicShiftBraid S S' R R' = cyclicShiftBraidL S S' R R' ≪≫ (cyclicShiftBraidR S S' R R').symm`, by definition.
2. *The four halves in canonical form* (Iso algebra over the landed stage chains of the two kits and their four Θ-block theorems):
   `cyclicShiftBraidL S S' R R' = cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S' ≪≫ (cyclicShiftThetaOmega R R' S S').symm` (from
   `thetaL_eq_strand`, `thetaLStrand_eq₁,₂,₃`, `middleΘ_head₁ … head₁₀`, `cyclicShiftOpen₀_dressing`, `thetaHead_eq_reduce₀`);
   `cyclicShiftBraidR S S' R R' = cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S' ≪≫ (cyclicShiftThetaOmega R R' S S').symm` (from
   `thetaR_eq_strand`, `thetaRStrand_eq₁,₂,₃`, `middleΘ_tail₁ … tail₁₀`, `cyclicShiftOpen₅_dressing`, `thetaTail_eq_reduce₅`); and the mirror
   twins `cyclicShiftMirrorBraidL R R' S S' = cyclicShiftMirrorOpen₀ S S' R R' ≪≫ cyclicShiftMirrorReduce₀ S S' R R' ≪≫
   (cyclicShiftMirrorThetaOmega S S' R R').symm`, `cyclicShiftMirrorBraidR R R' S S' = cyclicShiftMirrorOpen₅ S S' R R' ≪≫
   cyclicShiftMirrorReduce₅ S S' R R' ≪≫ (cyclicShiftMirrorThetaOmega S S' R R').symm` (from the mirror kit's chains and its head and tail
   theorems, the hypotheses of `middleThetaMirror_eq_canon_of_halves'`).
3. *The middle junction* `ρ : PRE ⊙ cyclicShiftMinWord R R' S S' ⊙ SUF ≅ cyclicShiftMirrorMinWord S S' R R'`, a definition: in strands
   `S'R R'S | RS' RS RR' | S'S R'R ⟶ R'S RS S'S` by `F`, `K(S',R)`, `F`, `K(R,R')` (two syllepses, two tensorators, frames).
4. *The two pseudonaturality cells between the opened block crossings.* `N1 = braidNat (braid S' R) (braid R' S)` is split by `braidNat_comp`
   along `f ⊗ₘ g ≅ (𝟙 ⊗ₘ g) ≫ (f ⊗ₘ 𝟙)` (the first-argument crossing `b_{S',R}` next to the block crossing), `N2 = braidNat (braid R' R)
   (braid S' S)` along `f ⊗ₘ g ≅ (f ⊗ₘ 𝟙) ≫ (𝟙 ⊗ₘ g)` (the second-argument crossing `b_{S',S}` next to it). Each half slide is, by the
   modification axiom of the hexagon that splits the passing block (`hexagonS_naturality (𝟙) (𝟙) h`, `hexagonR_naturality f (𝟙) (𝟙)`), the two
   slides of the block's strands, each a Yang–Baxter cell (`braidNat_snd_eq_viaBreen` for the second slot, the definition of
   `breenFramedIsoMirror` for the first), and between the two halves the two openings of the middle block crossing are compared by
   `blockBraiding_openLeft_eq_openRight`. So `N1⁻¹`, from the mirror kit's opening `blockBraidOpenL S' R R' S` to the lower kit's
   `blockBraidOpenR R S' S R'`, is `YB(S';R',S)`, `YB(R;R',S)`, `F`, `YBi(S';R,R')`, `YBi(S';R,S)`, and `N2`, from `blockBraidOpenL R R' S S'` to
   `blockBraidOpenR R' R S' S`, is `YBi(R';S',S)`, `YBi(R;S',S)`, `F`, `YB(R';R,S')`, `YB(R';R,S)`. THE ORDER OF THE SPLITTING IS PART OF THE
   PROOF: with the other order each half below differs from the mirror kit's reduction by a tetrahedron.
5. *The head half.* The path `π_{R,S}` (its five steps; `U(S',R)`, `U(S,S')`), `N1⁻¹`, `cyclicShiftReduce₀ R R' S S'` between PRE and SUF
   (r1 … r5: `YBi(R;S',R')`, `K(S',R')`, `YBi(R;S',S)`, `F`, `K(S',S)`), `ρ`, from `cyclicShiftMirrorOpenWord₀ S S' R R'` to
   `cyclicShiftMirrorMinWord S S' R R'`, equals `cyclicShiftMirrorReduce₀ S S' R R'` (r1ᵐ … r5ᵐ: `YB(S';R',S)`, `K(S',R')`, `YB(R;R',S)`, `F`,
   `K(R,R')`). After the independent cells are exchanged so that the two cells of the passing `b_{R',S}` come first: the two interchanges
   of the factors of PRE cancel; the zigzag of the symmetry axiom at the crossing `S'×S` (`syllepsis_zigzag_after…`, slot `(− ⊗ R') ⊗ R`)
   removes π's `U(S,S')` with r5's `K(S',S)`; r4's interchange cancels ρ's second; the kill through the Yang–Baxter at `(X,Y,Z) = (S',R,R')`
   (`braid_kill_through_yangBaxter_eq_tensorLeft S`, read with `ν⁻¹`) turns π's `U(S',R)` with N1's `(breenFramedIsoMirror S' R R')⁻¹` into
   `U(S',R)` with `breenFramedIsoMirror R S' R'`, which cancels r1; the kill through the Yang–Baxter at `(S',R,S)`
   (`…_eq_tensorRight … R'`) turns r3 with ρ's `K(S',R)` into `breenFramedIsoMirror S' R S` with `K(S',R)`, which cancels N1's
   `(breenFramedIsoMirror S' R S)⁻¹`; `U(S',R)` cancels `K(S',R)`. What is left — N1's two cells of the passing `b_{R',S}`, r2's `K(S',R')`,
   an interchange, ρ's `K(R,R')` — is r1ᵐ, r3ᵐ, r2ᵐ, r4ᵐ, r5ᵐ; the frames are compared cell by cell.
6. *The tail half.* The path `π_{S,R}` (`U(R',S)`, `U(R,R')`), `N2`, `cyclicShiftReduce₅ R R' S S'` between PRE and SUF (s1 … s5:
   `YBi(R;S',R')`, `K(S',R')`, `YB(R;R',S)`, `F`, `K(S,R')`), `ρ`, from `cyclicShiftMirrorOpenWord₅ S S' R R'`, equals
   `cyclicShiftMirrorReduce₅ S S' R R'` (s1ᵐ … s5ᵐ: `YB(S';R',S)`, `K(S',R')`, `YBi(R;S',S)`, `F`, `K(S',R)`): the kill through an interchange at
   `(P,Q,C,D) = (R,R',S',S)` (`braid_kill_through_interchange_right_eq`) and a cancellation of interchanges; the kill through the Yang–Baxter
   at `(R,R',S)` (`…_eq_tensorLeft S'`) turns s3 with `K(R,R')` into `(breenFramedIsoMirror R' R S)⁻¹` with `K(R,R')`, which cancels N2's cell;
   at `(R,R',S')` (`…_eq_tensorRight … S`, read with `ν⁻¹`) π's `U(R,R')` with N2's `breenFramedIsoMirror R' R S'` becomes `U(R,R')` with
   `(breenFramedIsoMirror R R' S')⁻¹`; the second chirality at `(R,R',S')` (`braid_kill_through_yangBaxter_second_eq_tensorRight … S`) turns s1
   with s2's `K(S',R')` into `breenFramedIsoMirror R R' S'` with `K(S',R')`; the two cells cancel; `U(R,R')` cancels `K(R,R')`; the kill through
   an interchange at `(S,R',R,S')` and a cancellation; the kill through the Yang–Baxter at `(S',R',S)` in the slot `R ⊗ −` turns N2's cell of
   `b_{S',S}` passing `R'` with `K(S',R')` into s1ᵐ's cell with `K(S',R')`; the zigzag of the symmetry axiom at the crossing `R'×S`
   (`syllepsis_zigzag_before…`) removes π's `U(R',S)` with `K(S,R')`. What is left is s1ᵐ … s5ᵐ; the frames are compared cell by cell.
7. *The two junctions.* With 2 substituted and `Ω⁻¹ ≪≫ Ω` cancelled between PRE and SUF, the head part of `thetaMirrorViaLower` is
   `cyclicShiftMirrorOpen₀ S S' R R' ≪≫ (the head path) ≪≫ ρ⁻¹`: the two ends of π are the openings of the cyclic shifts that the two `O₀`
   use (`cyclicShiftMirrorFramedLast` with `strandBlockOpenNested R' S S' R`; `cyclicShiftFramedLast` with `blockStrandOpenNested S R' R S'`),
   and the two ends of the opened N1 are their openings of the block crossings. The tail part likewise against the two `O₅`, which open
   by `…OpenAssoc`: the citations `strandBlock_openNested_eq_openAssoc S' R R' S`, `blockStrand_openNested_eq_openAssoc R S' S R'`.
8. *Assembly.* By 1, 2, 7 the right side is `Oᵐ₀ ≪≫ (head path) ≪≫ ρ⁻¹ ≪≫ ρ ≪≫ (tail path)⁻¹ ≪≫ (Oᵐ₅)⁻¹`; by 5, 6 this is
   `Oᵐ₀ ≪≫ cyclicShiftMirrorReduce₀ S S' R R' ≪≫ (cyclicShiftMirrorReduce₅ S S' R R')⁻¹ ≪≫ (Oᵐ₅)⁻¹`, which by 2 is the left side.

The symmetry axiom is used exactly twice (steps 5, 6); over a merely sylleptic `B` the two sides differ by `ν_{S,S'}` against `ν_{S',S}` and
`ν_{S,R'}` against `ν_{R',S}`. The derivations of steps 5, 6 were found and replayed in the crossing-word model
(`lean/.sandbox/G1/direct_plans/U6/out/P0_L_cc.out`, `P0_R_cc.out`). -/
theorem cyclicShiftMirrorBraid_eq_viaLower (R R' S S' : B) : cyclicShiftMirrorBraid R R' S S' = thetaMirrorViaLower R R' S S' :=
  cyclicShiftMirrorBraid_eq_viaLower_of_mirror_canon R R' S S' (cyclicShiftMirrorBraidL_eq_canon R R' S S')
    (cyclicShiftMirrorBraidR_eq_canon R R' S S')

end BraidedMonoidalBicategory

end Cattrace
