import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftB
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftC
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftD
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftE
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftF
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftG
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.XiCoreLRLeftH

/-!
# The lower route of the associativity of `Ξ` against the two cores of the cyclic-shift compatibility cell

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT, part `TetraMid/XiCoreLR`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §11. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Four free letters `A B C D` (in the middle tetrahedron T3: `(A, B, C, D) = (Y, Z', Z, X' ⊗ (X ⊗ Y'))`). In the rotation reading of
`Weak.ThreeBlockXiAssoc` (`ρ_A = b_{A,M}` rotates the cyclic word by its first block, `Ξ` composes two rotations, `ν` cancels a full
turn) the word

  `xiCoreLRSrc A B C D = ρ_{A⊗B} ; ρ_{(C⊗D)⊗A} ; ρ_{B⊗C}`

is the rotation by `A ⊗ B`, a rotation by the other three letters past `B` and the rotation by `B ⊗ C`; the target `xiAssocTgt A B C D` is
`ρ_{A⊗B} ; ρ_C`. Two routes:

* `xiCoreLRLeft`: split `ρ_{A⊗B}` and cancel the full turn `ρ_B ; ρ_{(C⊗D)⊗A}` — the three-object core
  `cyclicShiftXiSyllepsisLCore A B (C ⊗ D)` of brick G (`Ξ⁻¹_{C⊗D,A,B}`, `ν_{B,(C⊗D)⊗A}`) — leaving `ρ_A ; ρ_{B⊗C}`; then the lower route
  `xiAssocBot A B C D` of the associativity square of `Ξ` (`Ξ⁻¹_{D⊗A,B,C}`, `Ξ_{C⊗D,A,B}`);
* `xiCoreLRRight`: split `ρ_{B⊗C}` and cancel the full turn `ρ_{C⊗(D⊗A)} ; ρ_B` — the three-object core
  `cyclicShiftXiSyllepsisRCore C (D ⊗ A) B` of brick G″ (`Ξ⁻¹_{D⊗A,B,C}`, `ν_{C⊗(D⊗A),B}`).

The left route cancels the first `ρ_B` against the full turn and the right route the second: their equality is Stay's symmetry axiom
(`ν_{B,M} ▷ b_{B,M} = b_{B,M} ◁ ν_{M,B}`) once the two `Ξ_{C⊗D,A,B}` of the left route have met.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **REGION BOT-L3 of the middle tetrahedron** (DAG node `lem_three_block_swaps_residue_tetra_mid`; four free letters; statement
FROZEN 2026-12-02, G2 hand sg): the two routes `xiCoreLRLeft`, `xiCoreLRRight` from `ρ_{A⊗B} ; ρ_{(C⊗D)⊗A} ; ρ_{B⊗C}` to `ρ_{A⊗B} ; ρ_C` are equal.
Binder `[SymmetricMonoidalBicategoryWeak B]`: in the degree model (2-cells in `ℤ`, `ν_{P,Q} = ⟨P, Q⟩` for a bilinear form, every other cell
`0`) the left route has `⟨B, C + D + A⟩` and the right route `⟨C + D + A, B⟩`, equal for symmetric forms only. The pentagon cells agree one
for one (`π_{B,C,D,A}`, `π_{C,D,A,B}`, `π_{A,B,C,D}` in both routes): no associahedron.

Proof (in words; carried out in the part modules `TetraMid/XiCoreLRLeftA` … `H` over the generic `TetraMid/XiCoreLRZigzag`,
G3 hand GR, 2026-12-02, in the order (2), (3), (4) below with the exchanges the letters force). Write `M = (C ⊗ D) ⊗ A`, `M' = C ⊗ (D ⊗ A)`.
(1) Unfold the two cores and `xiAssocBot`. The left route is: `Ξ⁻¹_{C⊗D,A,B}`; `ν_{B,M}` on `b_{B,M} ⊙ b_{M,B}`; `(η^a_{B,C⊗D,A})⁻¹`; the cell of `b` at
`(U_A, a_{B,C,D})` and the whiskered inverse unit; then the ten cells of `xiAssocBot`: `η^a_{B,C,D⊗A}`, `(ε^a_{D⊗A,B,C})⁻¹`, `Ξ⁻¹_{D⊗A,B,C}`,
`π⁻¹_{B,C,D,A}`, the cells of `b` at `(U_A, a_{B,C,D})` (inverse) and `(U_B, a_{C,D,A})`, `Ξ_{C⊗D,A,B}`, `pentVar₂ C D A B⁻¹`, the cell of `b` at
`(U_C, a•_{D,A,B})`, `pentagonCell A B C D⁻¹`. The right route is: `pentagonCell B C D A`, the cell of `b` at `(a_{C,D,A}, U_B)` (inverse),
`(ε^a_{D⊗A,B,C})⁻¹`, `Ξ⁻¹_{D⊗A,B,C}`, `ν_{M',B}` on `b_{M',B} ⊙ b_{B,M'}`, and the same last three cells.
(2) The last three cells are common: cancel them. The two cells of `b` at `(U_A, a_{B,C,D})` of the left route are inverse to each other
once the whiskered unit pair between them is removed (triangle identity of the whiskered equivalence `a_{B,C,D} ⊗ U_A`,
`whiskerRightEquiv_assocUnit_assocCounit_*` of `Weak.ThreeBlockCells.AssocEquivTriangles`, with `η^a_{B,C,D⊗A}`, `π⁻¹_{B,C,D,A}` and
`(η^a_{B,C⊗D,A})⁻¹`: together these four are `pentagonCell B C D A` read between `a•_{B,C⊗D,A} ⊙ (a•_{B,C,D} ⊗ U_A) ⊙ a_{B⊗C,D,A}` and
`(U_B ⊗ a_{C,D,A}) ⊙ a•_{B,C,D⊗A}` — the definition of `pentagonCell` unfolded, landed normal form `pentagonCell_hom`).
(3) In the left route the cells between `Ξ⁻¹_{C⊗D,A,B}` and `Ξ_{C⊗D,A,B}` act behind the first two factors `b_{A,B⊗(C⊗D)} ⊙ a_{B,C⊗D,A}` of the
target of `Ξ⁻¹`, except `ν_{B,M}`, which consumes its third factor `b_{B,M}`. Replace `ν_{B,M} ▷ b_{B,M}` by `b_{B,M} ◁ ν_{M,B}` (Stay's
symmetry axiom in the landed form `syllepsis_symmetry B M`, up to the unitors): now `ν_{M,B}` consumes the full turn and the SECOND
`b_{B,M}`, which `Ξ⁻¹_{D⊗A,B,C}` has produced — after the slot change `M → M'` along `a_{C,D,A}` (`syllepsis_naturality` at
`(a_{C,D,A}, U_B)`; this produces the cell of `b` at `(a_{C,D,A}, U_B)` of the right route and, with the cell at `(U_B, a_{C,D,A})` of
`xiAssocBot`, nothing else). The first `b_{B,M}` is then untouched between `Ξ⁻¹_{C⊗D,A,B}` and `Ξ_{C⊗D,A,B}`, which cancel after exchanges.
(4) What is left is the right route; the junctions are exchanges of cells at disjoint places (`whisker_exchange`, on abstract letters). -/
theorem threeBlockXi_assocBot_coreLR (A B₁ C D : B) :
    xiCoreLRLeft A B₁ C D = xiCoreLRRight A B₁ C D := by
  ext
  rw [xiCoreLRLeft_hom_eq_chain A B₁ C D,
    xiCoreLRLeft_chain_eq_counit A B₁ C D,
    xiCoreLRLeft_counit_eq_natCancel A B₁ C D,
    xiCoreLRLeft_natCancel_eq_zigzag A B₁ C D,
    xiCoreLRLeft_zigzag_eq_symmetry A B₁ C D,
    xiCoreLRLeft_symmetry_eq_xiCancel A B₁ C D,
    xiCoreLRLeft_xiCancel_eq_sorted A B₁ C D,
    xiCoreLRLeft_sorted_eq_right A B₁ C D]

end BraidedMonoidalBicategory

end Cattrace
