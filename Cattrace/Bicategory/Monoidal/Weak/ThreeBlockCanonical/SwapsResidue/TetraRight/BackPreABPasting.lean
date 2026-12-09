import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region B5, junction J2: the pasting lemma (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/BackPreABPasting`: G2 hand t2, 2026-12-02.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute
by the naturality of the monoidal symmetry map and the unit maps"). The statement is the agent's.

One lemma in a bare bicategory `C`: two composites of the same eleven, resp. nine, 2-cells on words of free 1-cells are equal, because cells
on disjoint letters commute and one cell meets its inverse. It is the whole content of junction J2 of region B5 (shared pentagon
`π(By,Z,Ex,Y')` of the faces A and B): `TetraRight/BackPreAB` instantiates the letters at the six strands.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The pasting lemma of junction J2** (bare bicategory; the letters are free 1-cells, the cells free isomorphisms). In `tetraRightBackPre_viaA_eq_viaB` (`TetraRight/BackPreAB`): `x1 … x6` the word `ω₀ ⊙ a_{Y⊗Ez,Ex,Y'}`; `P` the six cells that carry the strand pentagon and the square of `a` at `a_{Z,X',X}` under `− ⊗ U_{Y'}`; `Q` the three cells of `π(Y,Z',Z,Ex) ⊗ U_{Y'}` (g1 of face B); `N` the naturality of `a` at `(a_{Y,Z',Z}, U_{Ex}, U_{Y'})` (f4 of face B); `D` the naturality of `a•` at `(U_{By}, a_{Z,X',X}, U_{Y'})` (f1 of face A); `G` the three cells of `U_{By} ⊗ pentVar₂ Z X' X Y'⁻¹` (f2 of face A); `PC` the internal `pentagonCell By Z Ex Y'`; `CU` the counit `U_{By} ⊗ ε_{Z,Ex,Y'}`; `HT` the square g3 of face A with its unit constraint; `PF = pentagonCell By Z X' Bx` (f5 of face A); `TR = tensorIdRight a_{Y,Z',Z} Ex Y'`. Left: the path of the form through face B; right: the path of the form through face A. Moves: `D⁻¹` passes `Q`, `N` (one block exchange); `PC` and `G` are exchanged; `TR⁻¹` passes `G`, `PC`, `CU`, `HT`, `PF⁻¹` (one block exchange) and cancels `TR`. Written by `lean/.sandbox/G2/tetra_right_t2/gen/gen_j2.py` with t1's `pathgen.py` (every move: `bicategory` to a focused form, then one `rw`). -/
theorem tetraRightBackPre_pasting_AB {a0 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 c1 c2 c3 e1 e2 : C}
    {x1 : a0 ⟶ a1}
    {x2 : a1 ⟶ a2}
    {x3 : a2 ⟶ a3}
    {x4 : a3 ⟶ a4}
    {x5 : a4 ⟶ a5}
    {x6 : a5 ⟶ a6}
    {u1 : a2 ⟶ b1}
    {u2 : b1 ⟶ b2}
    {u3 : b2 ⟶ a4}
    {v1 : b1 ⟶ b3}
    {v2 : b3 ⟶ a5}
    {n1 : b3 ⟶ b4}
    {n2 : b4 ⟶ a6}
    {n3 : b4 ⟶ a6}
    {d1 : a1 ⟶ b5}
    {d2 : b5 ⟶ b1}
    {g1 : a0 ⟶ c1}
    {g2 : c1 ⟶ c2}
    {g3 : c2 ⟶ b5}
    {p1 : b5 ⟶ c2}
    {p2 : c2 ⟶ b4}
    {h1 : c1 ⟶ c3}
    {h2 : c3 ⟶ b4}
    {f1 : a0 ⟶ e1}
    {f2 : e1 ⟶ e2}
    {f3 : e2 ⟶ c3}
    (P : x3 ≫ x4 ≅ u1 ≫ u2 ≫ u3)
    (Q : u2 ≫ u3 ≫ x5 ≅ v1 ≫ v2)
    (N : v2 ≫ x6 ≅ n1 ≫ n2)
    (D : d1 ≫ d2 ≅ x2 ≫ u1)
    (G : x1 ≫ d1 ≅ g1 ≫ g2 ≫ g3)
    (PC : d2 ≫ v1 ≫ n1 ≅ p1 ≫ p2)
    (CU : g3 ≫ p1 ≅ 𝟙 c2)
    (HT : g2 ≫ p2 ≅ h1 ≫ h2)
    (PF : f1 ≫ f2 ≫ f3 ≅ g1 ≫ h1)
    (TR : n2 ≅ n3) :
    (𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1) ◁ (D.inv ▷ (u2 ≫ u3 ≫ x5 ≫ x6)) ⊗≫ (x1 ≫ d1 ≫ d2) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1) ◁ N.hom ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ (x1 ≫ d1) ◁ (PC.hom ▷ (n3)) ⊗≫ G.hom ▷ (p1 ≫ p2 ≫ n3) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n3)) ⊗≫ (g1) ◁ (HT.hom ▷ (n3)) ⊗≫ PF.inv ▷ (h2 ≫ n3) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) : x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6 ⟶ f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) =
      𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1 ≫ n2) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ (PC.hom ▷ (n2)) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n2)) ⊗≫ (g1) ◁ (HT.hom ▷ (n2)) ⊗≫ PF.inv ▷ (h2 ≫ n2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by
  calc 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1) ◁ (D.inv ▷ (u2 ≫ u3 ≫ x5 ≫ x6)) ⊗≫ (x1 ≫ d1 ≫ d2) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1) ◁ N.hom ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ (x1 ≫ d1) ◁ (PC.hom ▷ (n3)) ⊗≫ G.hom ▷ (p1 ≫ p2 ≫ n3) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n3)) ⊗≫ (g1) ◁ (HT.hom ▷ (n3)) ⊗≫ PF.inv ▷ (h2 ≫ n3) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2)
      = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1) ◁ (D.inv ▷ (u2 ≫ u3 ≫ x5 ≫ x6) ≫ (d1 ≫ d2) ◁ (𝟙 (u2 ≫ u3 ≫ x5 ≫ x6) ⊗≫ Q.hom ▷ (x6) ⊗≫ (v1) ◁ N.hom ⊗≫ 𝟙 (v1 ≫ n1 ≫ n2) : u2 ≫ u3 ≫ x5 ≫ x6 ⟶ v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ (x1 ≫ d1) ◁ (PC.hom ▷ (n3)) ⊗≫ G.hom ▷ (p1 ≫ p2 ≫ n3) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n3)) ⊗≫ (g1) ◁ (HT.hom ▷ (n3)) ⊗≫ PF.inv ▷ (h2 ≫ n3) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1) ◁ ((x2 ≫ u1) ◁ (𝟙 (u2 ≫ u3 ≫ x5 ≫ x6) ⊗≫ Q.hom ▷ (x6) ⊗≫ (v1) ◁ N.hom ⊗≫ 𝟙 (v1 ≫ n1 ≫ n2) : u2 ≫ u3 ≫ x5 ≫ x6 ⟶ v1 ≫ n1 ≫ n2) ≫ D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ (x1 ≫ d1) ◁ (PC.hom ▷ (n3)) ⊗≫ G.hom ▷ (p1 ≫ p2 ≫ n3) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n3)) ⊗≫ (g1) ◁ (HT.hom ▷ (n3)) ⊗≫ PF.inv ▷ (h2 ≫ n3) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by rw [← whisker_exchange D.inv (𝟙 (u2 ≫ u3 ≫ x5 ≫ x6) ⊗≫ Q.hom ▷ (x6) ⊗≫ (v1) ◁ N.hom ⊗≫ 𝟙 (v1 ≫ n1 ≫ n2) : u2 ≫ u3 ≫ x5 ≫ x6 ⟶ v1 ≫ n1 ≫ n2)]
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ ((x1 ≫ d1) ◁ PC.hom ≫ G.hom ▷ (p1 ≫ p2)) ▷ (n3) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n3)) ⊗≫ (g1) ◁ (HT.hom ▷ (n3)) ⊗≫ PF.inv ▷ (h2 ≫ n3) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ (G.hom ▷ (d2 ≫ v1 ≫ n1) ≫ (g1 ≫ g2 ≫ g3) ◁ PC.hom) ▷ (n3) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n3)) ⊗≫ (g1) ◁ (HT.hom ▷ (n3)) ⊗≫ PF.inv ▷ (h2 ≫ n3) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by rw [whisker_exchange G.hom PC.hom]
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ ((𝟙 (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ PC.hom ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2)) ⊗≫ (g1) ◁ HT.hom ⊗≫ PF.inv ▷ (h2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2) : x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1 ⟶ f1 ≫ f2 ≫ f3 ≫ h2) ▷ (n3) ≫ (f1 ≫ f2 ≫ f3 ≫ h2) ◁ TR.inv) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.hom ⊗≫ ((x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ TR.inv ≫ (𝟙 (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ PC.hom ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2)) ⊗≫ (g1) ◁ HT.hom ⊗≫ PF.inv ▷ (h2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2) : x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1 ⟶ f1 ≫ f2 ≫ f3 ≫ h2) ▷ (n2)) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by rw [← whisker_exchange (𝟙 (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ PC.hom ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2)) ⊗≫ (g1) ◁ HT.hom ⊗≫ PF.inv ▷ (h2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2) : x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1 ⟶ f1 ≫ f2 ≫ f3 ≫ h2) TR.inv]
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ (TR.hom ≫ TR.inv) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1 ≫ n2) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ (PC.hom ▷ (n2)) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n2)) ⊗≫ (g1) ◁ (HT.hom ▷ (n2)) ⊗≫ PF.inv ▷ (h2 ≫ n2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ (x1 ≫ d1 ≫ d2 ≫ v1 ≫ n1) ◁ (𝟙 (n2)) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1 ≫ n2) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ (PC.hom ▷ (n2)) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n2)) ⊗≫ (g1) ◁ (HT.hom ▷ (n2)) ⊗≫ PF.inv ▷ (h2 ≫ n2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (x1 ≫ x2 ≫ x3 ≫ x4 ≫ x5 ≫ x6) ⊗≫ (x1 ≫ x2) ◁ (P.hom ▷ (x5 ≫ x6)) ⊗≫ (x1 ≫ x2 ≫ u1) ◁ (Q.hom ▷ (x6)) ⊗≫ (x1 ≫ x2 ≫ u1 ≫ v1) ◁ N.hom ⊗≫ (x1) ◁ (D.inv ▷ (v1 ≫ n1 ≫ n2)) ⊗≫ G.hom ▷ (d2 ≫ v1 ≫ n1 ≫ n2) ⊗≫ (g1 ≫ g2 ≫ g3) ◁ (PC.hom ▷ (n2)) ⊗≫ (g1 ≫ g2) ◁ (CU.hom ▷ (p2 ≫ n2)) ⊗≫ (g1) ◁ (HT.hom ▷ (n2)) ⊗≫ PF.inv ▷ (h2 ≫ n2) ⊗≫ 𝟙 (f1 ≫ f2 ≫ f3 ≫ h2 ≫ n2) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
