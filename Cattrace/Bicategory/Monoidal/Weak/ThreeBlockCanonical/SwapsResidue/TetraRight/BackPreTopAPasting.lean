import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region B5, junction J1: the pasting lemma (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/BackPreTopAPasting`: G2 hand t2, 2026-12-02.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute
by the naturality of the monoidal symmetry map and the unit maps"). The statement is the agent's.

One lemma in a bare bicategory `C`: two composites of 2-cells on words of free 1-cells are equal, given that one cell is the composite of
two others on its window, because cells on disjoint letters commute. It is junction J1 of region B5 (entering face A) without its brick:
`TetraRight/BackPreTopA` instantiates the letters at the six strands and supplies the hypothesis from `TetraRight/StrandSlot`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The pasting lemma of junction J1** (bare bicategory; the letters are free 1-cells, the cells free isomorphisms). In `tetraRightBackPre_top_eq_viaA` (`TetraRight/BackPreTopA`): `x1 … x6` the word `ω₀ ⊙ a_{Y⊗Ez,Ex,Y'}`; `FW` the five-strand cell inverted under `− ⊗ U_{Y'}` between its two triple tensorators (as the pre cell `tetraRightTopPreIso` of the upper frame carries it); `F1` the nine cells that carry its last four cells and its second cell under `− ⊗ U_{Y'}` letter by letter; `F2` its first cell `pentagonCell By Z X' X` inverted under `− ⊗ U_{Y'}` between tensorators (g1 of face A); `RP = rebracketPre By Z X' X Y'`; `N` the naturality of `a` at `(a_{Y,Z',Z}, U_{Ex}, U_{Y'})`; `PV = pentVar₂ W X' X Y'` (R3 of `Θ_R(X, X', W, Y')` inverted). Hypothesis `hB`: `FW` is `F1` followed by `F2` (in T2: the brick `tetraRightStrandChain_tensorRight`). Moves: `FW` is replaced by `hB`; `N` passes `F2`, `RP⁻¹` (one block exchange). Written by `lean/.sandbox/G2/tetra_right_t2/gen/gen_j1.py` with t1's `pathgen.py`. -/
theorem tetraRightBackPre_pasting_topA {a0 a1 a2 a3 a4 a5 a6 b6 b3 b1 b4 e1 e2 c3 : C}
    {x1 : a0 ⟶ a1}
    {x2 : a1 ⟶ a2}
    {x3 : a2 ⟶ a3}
    {x4 : a3 ⟶ a4}
    {x5 : a4 ⟶ a5}
    {x6 : a5 ⟶ a6}
    {rr : a2 ⟶ b6}
    {aa : b6 ⟶ b3}
    {v2 : b3 ⟶ a5}
    {u1 : a2 ⟶ b1}
    {v1 : b1 ⟶ b3}
    {n1 : b3 ⟶ b4}
    {n2 : b4 ⟶ a6}
    {f1 : a0 ⟶ e1}
    {f2 : e1 ⟶ e2}
    {w : e2 ⟶ b6}
    {f3 : e2 ⟶ c3}
    {h2 : c3 ⟶ b4}
    (FW : x3 ≫ x4 ≫ x5 ≅ rr ≫ aa ≫ v2)
    (F1 : x3 ≫ x4 ≫ x5 ≅ u1 ≫ v1 ≫ v2)
    (F2 : u1 ≫ v1 ≅ rr ≫ aa)
    (RP : f1 ≫ f2 ≫ w ≅ x1 ≫ x2 ≫ rr)
    (N : v2 ≫ x6 ≅ n1 ≫ n2)
    (PV : f3 ≫ h2 ≅ w ≫ aa ≫ n1)
    (hB : (𝟙 (x3 ≫ x4 ≫ x5) ⊗≫ FW.hom ⊗≫ 𝟙 (rr ≫ aa ≫ v2) : x3 ≫ x4 ≫ x5 ⟶ rr ≫ aa ≫ v2) = 𝟙 (x3 ≫ x4 ≫ x5) ⊗≫ F1.hom ⊗≫ F2.hom ▷ (v2) ⊗≫ 𝟙 (rr ≫ aa ≫ v2)) :
    (𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (FW.hom ▷ (x6)) ⊗≫ RP.inv ▷ (aa ≫ v2 ≫ x6) ⊗≫ (f1 ≫ f2 ≫ w ≫ aa) ◁ N.hom ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) : x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6 ⟶ f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) =
      𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (F1.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1 ≫ x2) ◁ (F2.hom ▷ (n1 ≫ n2)) ⊗≫ RP.inv ▷ (aa ≫ n1 ≫ n2) ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by
  calc 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (FW.hom ▷ (x6)) ⊗≫ RP.inv ▷ (aa ≫ v2 ≫ x6) ⊗≫ (f1 ≫ f2 ≫ w ≫ aa) ◁ N.hom ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2)
      = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ ((𝟙 (x3 ≫ x4 ≫ x5) ⊗≫ FW.hom ⊗≫ 𝟙 (rr ≫ aa ≫ v2)) ▷ (x6)) ⊗≫ RP.inv ▷ (aa ≫ v2 ≫ x6) ⊗≫ (f1 ≫ f2 ≫ w ≫ aa) ◁ N.hom ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ ((𝟙 (x3 ≫ x4 ≫ x5) ⊗≫ F1.hom ⊗≫ F2.hom ▷ (v2) ⊗≫ 𝟙 (rr ≫ aa ≫ v2)) ▷ (x6)) ⊗≫ RP.inv ▷ (aa ≫ v2 ≫ x6) ⊗≫ (f1 ≫ f2 ≫ w ≫ aa) ◁ N.hom ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by rw [hB]
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (F1.hom ▷ (x6)) ⊗≫ ((𝟙 (x1 ≫ x2 ≫ u1 ≫ v1) ⊗≫ (x1 ≫ x2) ◁ F2.hom ⊗≫ RP.inv ▷ (aa) ⊗≫ 𝟙 (f1 ≫ f2 ≫ w ≫ aa) : x1 ≫ x2 ≫ u1 ≫ v1 ⟶ f1 ≫ f2 ≫ w ≫ aa) ▷ (v2 ≫ x6) ≫ (f1 ≫ f2 ≫ w ≫ aa) ◁ N.hom) ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (F1.hom ▷ (x6)) ⊗≫ ((x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ≫ (𝟙 (x1 ≫ x2 ≫ u1 ≫ v1) ⊗≫ (x1 ≫ x2) ◁ F2.hom ⊗≫ RP.inv ▷ (aa) ⊗≫ 𝟙 (f1 ≫ f2 ≫ w ≫ aa) : x1 ≫ x2 ≫ u1 ≫ v1 ⟶ f1 ≫ f2 ≫ w ≫ aa) ▷ (n1 ≫ n2)) ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by rw [← whisker_exchange (𝟙 (x1 ≫ x2 ≫ u1 ≫ v1) ⊗≫ (x1 ≫ x2) ◁ F2.hom ⊗≫ RP.inv ▷ (aa) ⊗≫ 𝟙 (f1 ≫ f2 ≫ w ≫ aa) : x1 ≫ x2 ≫ u1 ≫ v1 ⟶ f1 ≫ f2 ≫ w ≫ aa) N.hom]
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (F1.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1 ≫ x2) ◁ (F2.hom ▷ (n1 ≫ n2)) ⊗≫ RP.inv ▷ (aa ≫ n1 ≫ n2) ⊗≫ (f1 ≫ f2) ◁ (PV.inv ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
