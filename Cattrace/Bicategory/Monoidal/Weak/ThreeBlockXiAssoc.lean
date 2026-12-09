import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotSquare

/-!
# The three-block braiding cell `Ξ` is associative (the rotation cocycle)

DAG node `lem_three_block_xi_associativity` (brick TΞ of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §2–§3, G2 hand sg, 2026-12-02). Source: Campbell–Ponto, proof of Proposition 6.11,
Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map");
Stay's braided axioms (1,3), (3,1), (2,2) and the Breen polytope and the two sylleptic axioms
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1182–1940, 1942–2087). The statement is the agent's.

**The rotation reading.** On a cyclic word of blocks the braiding `b_{A,M} : A ⊗ M → M ⊗ A` rotates the word by its first block `A`
(`ρ_A`). The three-block cell `Ξ_{X,Y,Z} = threeBlockXiIso X Y Z : b_{Y,Z⊗X} ⊙ a_{Z,X,Y} ⊙ b_{Z,X⊗Y} ≅ a•_{Y,Z,X} ⊙ b_{Y⊗Z,X} ⊙ a•_{X,Y,Z}`
is the composition law `ρ_Y ; ρ_Z ≅ ρ_{Y⊗Z}` of two rotations of the word `Y Z X`. For a word of four blocks `A B C D` the rotation by
`A ⊗ (B ⊗ C)`, re-read as the rotation by `(A ⊗ B) ⊗ C`, has two decompositions, and the square

```
  ρ_A ; ρ_{B⊗C}  ──Ξ_{D,A,B⊗C}──▶  ρ_{A⊗(B⊗C)}  ──(a-glue)──▶  ρ_{(A⊗B)⊗C}  ──Ξ⁻¹_{D,A⊗B,C}──▶  ρ_{A⊗B} ; ρ_C
       │                                                                                              ▲
       └──Ξ⁻¹_{D⊗A,B,C}──▶  ρ_A ; ρ_B ; ρ_C  ──(a-glue)──▶  ρ_A ; ρ_B ; ρ_C  ──Ξ_{C⊗D,A,B}──▶  ──(a-glue)──┘
```

commutes: `Ξ` is a 2-cocycle for the composition of rotations. The a-glue is forced by the bracketings and is made of the
pseudonaturality 2-cells of `b` at the four associators `a•_{A,B,C}`, `a_{B,C,D}`, `a_{C,D,A}`, `a•_{D,A,B}` (an identity in the other
slot), the four pentagon cells `pentRev D A B C`, `pentagonator B C D A`, `pentVar₂ C D A B`, `pentagonCell A B C D`, and units and
counits of `a`. `xiAssocTop` is the upper route, `xiAssocBot` the lower one; both are definite composites of landed cells, glued by
`≪⊗≫` (associators and unitors of `B` only).

Twist count (the degree model: 2-cells in `ℤ`, `ν_{A,M} = ⟨deg A, deg M⟩` for a bilinear form, every other cell `0`): upper route
`(A,B⊗C) − (A⊗B,C) = (A,B) − (B,C)`, lower route `−(B,C) + (A,B)`: equal for EVERY bilinear form, symmetric or not, so no use of the
symmetry axiom is expected in the proof. The theorem is nevertheless stated over `[SymmetricMonoidalBicategoryWeak B]`, the class of
its consumers (the residue (Σ)), where every equation between parallel composites of constraint cells holds; the two routes are
defined over `[SyllepticMonoidalBicategoryStructWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Brick TΞ** (DAG node `lem_three_block_xi_associativity`): the three-block braiding cell is associative — the two routes
`xiAssocTop`, `xiAssocBot` from `ρ_A ; ρ_{B⊗C}` to `ρ_{A⊗B} ; ρ_C` on the cyclic word `A B C D` agree. A finite identity on four free
0-cells between composites of constraint cells of a symmetric monoidal bicategory (four `Ξ`, four pseudonaturality cells of `b` at
associators, four pentagon cells, units and counits of `a`).

Proof (in words; the plan of the node, to be cut into regions by its owner — every region a named theorem). Write
`Ξ = Ξ° ; ν` with `Ξ°_{X,Y,Z}` the composite (x1)–(x4) of `threeBlockXiIso` (`R_{Y|Z,X}`, `ε_a`, `R_{Z|X,Y}`, `S⁻¹_{Z,Y|X}`, `η_a⁻¹`, `ε_a`,
`b_{(b_{Y,Z},U_X)}`) and `ν` the last factor `X ⊗ ν_{Y,Z}`. (1) ν-part. The four syllepses are `ν_{A,B⊗C}`, `ν_{A⊗B,C}⁻¹` (upper) and
`ν_{B,C}⁻¹`, `ν_{A,B}` (lower), each whiskered by `D` (resp. `D ⊗ A`, `C ⊗ D`). Split `ν_{A,B⊗C}` by `syllepsis_hexR_counit_form A B C` into
`ν_{A,B}`, `ν_{A,C}` framed by `R_{A|B,C}`, `S_{B,C|A}`, and `ν_{A⊗B,C}` by `syllepsis_hexS_counit_form A B C` into `ν_{A,C}`, `ν_{B,C}` framed
by `S_{A,B|C}`, `R_{C|A,B}` (`Weak.SyllepsisCounitForms`, in the `D`-whiskered forms of `Weak.SyllepsisCounitFormsWhisker`); slide the
elementary twists to the canonical slot by `syllepsis_naturality` and `whisker_exchange`; `ν_{A,C}` cancels `ν_{A,C}⁻¹`, and `ν_{A,B}`,
`ν_{B,C}⁻¹` match the lower route's. (2) Braided part: what remains is an equation between composites of the hexagon cells
`R`, `S` at the objects `A, B, C, D` and their binary tensor products, the pseudonaturality cells of `b` at braidings and associators, the
pentagon cells and the units/counits of `a`, between 1-cells with the same underlying braid. The hexagons with a compound entry —
upper: `R_{A|B⊗C,D}`, `R_{B⊗C|D,A}`, `S_{B⊗C,A|D}`, `R_{A⊗B|C,D}`, `R_{C|D,A⊗B}`, `S_{C,A⊗B|D}`; lower: `R_{B|C,D⊗A}`, `R_{C|D⊗A,B}`,
`S_{C,B|D⊗A}`, `R_{A|B,C⊗D}`, `R_{B|C⊗D,A}`, `S_{B,A|C⊗D}` — are opened to hexagons at single objects by Stay's axioms: (1,3)
(`shuffle_1_3`) for `R` with a compound in a target slot, (3,1) (`shuffle_3_1`) for `S` with a compound in a source slot, (2,2)
(`shuffle_2_2`) where two blocks cross (`b_{A⊗B,C⊗D}`, `b_{B⊗C,D⊗A}`), in the opened forms `blockStrand_openNested_eq_openAssoc`,
`strandBlock_openNested_eq_openAssoc`, `blockBraiding_openLeft_eq_openRight` (`Weak.BlockStrandTwoOpenings`, `Weak.StrandBlockTwoOpenings`,
`Weak.BlockBraidingTwoOpenings`); the single-object hexagons then match pairwise after `hexagonR_naturality`/`hexagonS_naturality` at the
associators (which absorb the four pseudonaturality cells of `b` at associators and the pentagon cells, with the associahedron for the
four-letter rebracketings) and the Breen axiom where two crossings are exchanged. (3) Assemble (1) and (2).

Proof as carried out (region split of the owner, G2 hand tx; `ThreeBlockXiAssoc/`): in the `D`-first frame `xiNF` of
`ThreeBlockXiAssoc.Frame` the upper route is the image `D ⊗ xiTurnTop` of the upper route of the three-letter full turn
(`xiAssocTop_eq_normalForm`, region SqT), the lower route is the image `D ⊗ xiTurnBot` of its lower route (`xiAssocBot_eq_normalForm`,
region SqB: the braided part (2) on four letters), and the two full-turn routes agree (`threeBlockXi_fullTurn_assoc`, region E3: the
ν-part (1) and the Breen axiom on three letters). -/
theorem threeBlockXi_assoc (A B₁ C D : B) : xiAssocTop A B₁ C D = xiAssocBot A B₁ C D := by
  rw [xiAssocTop_eq_normalForm, xiAssocBot_eq_normalForm, threeBlockXi_fullTurn_assoc]

end BraidedMonoidalBicategory

end Cattrace
