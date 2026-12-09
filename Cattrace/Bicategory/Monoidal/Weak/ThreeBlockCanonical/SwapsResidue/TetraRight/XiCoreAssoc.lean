import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.XiCoreAssocDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.XiCoreAssocTopForm
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.XiCoreAssocBotFormA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.XiCoreAssocBotFormB
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.XiCoreAssocBotFormC

/-!
# The associativity of `Ξ` with one full turn in front (the `Ξ`/`ν` half of the right tetrahedron T2)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/XiCoreAssoc`: G2 hand t2, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); Stay's syllepsis and its modification axiom
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1942–1954). The statement is the agent's.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- REGION T2-L2 (DAG node `lem_three_block_swaps_residue_tetra_right`; four free letters; the `Ξ`/`ν` half of the right tetrahedron):
the two routes `ρ_{(B⊗C)⊗D} ; ρ_{A⊗B} ; ρ_C ⇒ ρ_{B⊗C}` of `TetraRight/XiCoreAssocDefs` agree — "`Ξ` is associative, with one full turn in
front". True in the symmetric class (both sides are composites of constraint cells with the same ends); degree model (2-cells in `ℤ`,
`ν_{X,Y} = ⟨X, Y⟩` for a bilinear form, `Ξ_{X,Y,Z} ↦ ⟨Y, Z⟩`, the core at `(A', C', D') ↦ ⟨A'⊗C', D'⟩ − ⟨D', A'⟩`): both sides are
`⟨(B⊗C)⊗D, A⟩ − ⟨A, B⟩ + ⟨B, C⟩` for every bilinear form (no symmetry flip, as for the brick TΞ); the binder is the brick's.

Proof (in words; one closing input per step). Write `T = xiAssocTop A B C D`, `Bt = xiAssocBot A B C D` (`Weak.ThreeBlockXiAssoc.Defs`),
`β = b_{(B⊗C)⊗D,A}`.
(1) THE UPPER ROUTE IS `(β ◁ T⁻¹) ; ν_{(B⊗C)⊗D,A}`. Unfold `xiCoreAssocTop`, the core `cyclicShiftXiSyllepsisRCore (B ⊗ C) D A` (the inverse
counit of `a` at `(D, A, B⊗C)`, `Ξ⁻¹_{D,A,B⊗C}`, `ν_{(B⊗C)⊗D,A}`) and `T`. The front is the last three factors of `T` inverted (`Ξ_{D,A⊗B,C}`,
the inverse unit of `a`, the cell of `b` at `(a•_{A,B,C}, U_D)`). `pentRev D A B C` and the counit of `a` at `(D⊗A, B, C)` of the back act
on the closing word behind `a•_{D,A,B⊗C}` and commute with `Ξ⁻¹_{D,A,B⊗C}` and `ν` (`whisker_exchange`): they are the second and third
factors of `T` inverted. The inverse counit of `a` at `(D, A, B⊗C)` of the core and the inverse unit of `a` at `(D, A, B⊗C)` of the back,
with `Ξ⁻¹` and `ν` between them, are one zigzag: after `whisker_exchange` the left triangle identity of `a ⊣ a•`
(`assocUnit_assocCounit_left`, `Weak.ThreeBlockCells.AssocEquivTriangles`).
(2) BRICK TΞ: `T = Bt` (`threeBlockXi_assoc A B C D`, `Weak.ThreeBlockXiAssoc`), so the upper route is `(β ◁ Bt⁻¹) ; ν_{(B⊗C)⊗D,A}`.
(3) THE FULL TURN PASSES THE LOWER ROUTE. In `Bt⁻¹` the factors after the cell of `b` at `(U_A, a_{B,C,D})` (the cell of `b` at
`(U_B, a_{C,D,A})`, `pentagonator B C D A`, `Ξ_{D⊗A,B,C}`, the counit and the unit of `a`) act behind `b_{A,(B⊗C)⊗D}` or on
`a_{B,C,D} ⊗ U_A` behind `β ⊙ b_{A,(B⊗C)⊗D}`; `ν_{(B⊗C)⊗D,A}` is moved in front of them (`whisker_exchange`; for the pentagonator after
the next step). (4) THE MODIFICATION AXIOM OF `ν` at `(a_{B,C,D}, U_A)` (`syllepsis_naturality (assoc B C D) (𝟙 A)`): the cell of `b` at
`(U_A, a_{B,C,D})` followed by `ν_{(B⊗C)⊗D,A}` whiskered by `a_{B,C,D} ⊗ U_A` is the cell of `b` at `(a_{B,C,D}, U_A)` inverted followed by
`ν_{B⊗(C⊗D),A}` — the second factor of the lower front and the syllepsis of the core `cyclicShiftXiSyllepsisRCore B (C ⊗ D) A`.
(5) What remains is the lower route up to the order of commuting cells and one zigzag: `Ξ⁻¹_{C⊗D,A,B}` of `Bt⁻¹` is whiskered by
`pentVar₂ C D A B`'s target `a•_{C⊗D,A,B} ⊙ …`, in the lower route the core inserts `a•_{C⊗D,A,B} ⊙ a_{C⊗D,A,B}` by the inverse counit and
the back removes `a_{C⊗D,A,B} ⊙ a•_{C⊗D,A,B}` by the inverse unit after `pentVar₂`: the right triangle identity of `a ⊣ a•`
(`assocUnit_assocCounit_right`) after `whisker_exchange` (the cell of `b` at `(U_C, a•_{D,A,B})` and `pentVar₂` act behind
`b_{A⊗B,C⊗D}`, the core in front of it). No pentagon identity is used: the four pentagon cells occur once on each side. -/
theorem threeBlockXi_assoc_coreR (A B₁ C D : B) : xiCoreAssocTop A B₁ C D = xiCoreAssocBot A B₁ C D := by
  ext
  rw [xiCoreAssocTop_hom_eq A B₁ C D, xiCoreAssocBot_hom_eq_zigzag A B₁ C D, xiCoreAssocBot_zigzag_eq_modif A B₁ C D,
    xiCoreAssocBot_modif_eq_form A B₁ C D, threeBlockXi_assoc A B₁ C D]

end BraidedMonoidalBicategory

end Cattrace
