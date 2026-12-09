import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), junction J6 of the pre cells: the pasting chain, segment B1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), junction J6 of region T2-B5`, part `TetraRight/BackPreFrontBot/PastingB1`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"). The statements
are the agent's.

One segment of the pasting chain of junction J6 (`tetraRightBackPre_viaFront_eq_bot`, `TetraRight/BackPreFrontBot`), in a bare
bicategory `C` (free letters, free isomorphisms between words, the facts used as hypotheses); the segments compose in
`TetraRight/BackPreFrontBot/PastingChain`. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_j6.py`
with `gen/pathkit.py`, `gen/pathgen.py` (every move: `bicategory` to a focused form of the composite, then one `rw`).

Letters (instantiated in `TetraRight/BackPreFrontBot/Hom` at the six strands; `g = a•_{X',X,Y'} : D ⟶ Ex ⊗ Y'` with `D = X' ⊗ Bx`,
`f₂ = a_{Z,X',Bx}`, `h = U_Z ⊗ g`, `W = By ⊗ Z`): `S0` the common source word, `P` the first eleven cells of both forms (one cell);
`A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI` the word behind them (`t3 = U_Y ⊗ (U_{Ez} ⊗ g)`, `aI = a•_{Y,Ez,Ex⊗Y'}`); `c1 ≫ … ≫ c5` the target word
(`c4 = U_W ⊗ g`); `k`, `kp`, `k2`, `k2p` the letters `a_{Y,Z',Z} ⊗ U`, `a•_{Y,Z',Z} ⊗ U` at `D` and at `Ex ⊗ Y'`; `r·`, `h·`, `d·`, `e·`, `A·`
whiskerings of `h`, `f₂` and associators; `s1`, `s1o`, `ss`, `rr`, `yy`, `c4o` the 1-cell `g` tensored with identities in their bracketings.
Cells: `pRD`, `pRE` the pentagon cell `pentRev Y Z' Z −` at `D` and at `Ex ⊗ Y'`; `pCD = pentagonCell By Z X' Bx`; `aN·`, `asN·` naturality
squares of `a•`, `a`; `wL`, `wR`, `wRp` whiskered squares; `eC`, `eC2` whiskered counits; `hA`, `hA2` units; `bI` the interchange of
`a_{Y,Z',Z}` and `g`; `tL·`, `tI·`, `u·`, `tY` tensorators and unit constraints of `⊗`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, junction J6 of the pre cells of T2: the lower pre cell, segment 1** (bare bicategory; generated calc chain, `gen/pathkit.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 11 cells is brought to one of 13 cells by 1 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hNg`). -/
theorem tetraRightBackPreFrontBot_pasting_b1 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 : C}
    {S0 : o1 ⟶ o2}
    {A0 : o1 ⟶ o3}
    {t1 : o3 ⟶ o4}
    {t2 : o4 ⟶ o5}
    {t3 : o5 ⟶ o6}
    {aI : o6 ⟶ o2}
    {c1 : o1 ⟶ o7}
    {c2 : o7 ⟶ o8}
    {c3 : o8 ⟶ o9}
    {c4 : o9 ⟶ o10}
    {c5 : o10 ⟶ o2}
    {aI0 : o5 ⟶ o11}
    {s1o : o11 ⟶ o2}
    {s1 : o11 ⟶ o2}
    {kp : o11 ⟶ o9}
    {k : o9 ⟶ o11}
    {k2 : o10 ⟶ o2}
    {d1o : o1 ⟶ o12}
    {A1 : o12 ⟶ o4}
    {d1 : o1 ⟶ o12}
    {A1i : o4 ⟶ o12}
    {e1 : o12 ⟶ o9}
    {rr : o5 ⟶ o6}
    {ss : o11 ⟶ o2}
    (P : S0 ≅ A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI)
    (aNg : t3 ≫ aI ≅ aI0 ≫ s1o)
    (tILg : s1o ≅ s1)
    (eC : kp ≫ k ≅ 𝟙 o11)
    (asNf : d1o ≫ A1 ≅ A0 ≫ t1)
    (tILf : d1o ≅ d1)
    (pRD : t2 ≫ aI0 ≫ kp ≅ A1i ≫ e1)
    (hA : 𝟙 o12 ≅ A1 ≫ A1i)
    (pCD : c1 ≫ c2 ≫ c3 ≅ d1 ≫ e1)
    (bI : c4 ≫ k2 ≅ k ≫ s1)
    (tIRa : c5 ≅ k2)
    (tY : t3 ≅ rr)
    (aNm : rr ≫ aI ≅ aI0 ≫ ss)
    (uS : ss ≅ s1o)
    (hNg : (𝟙 (t3 ≫ aI) ⊗≫ aNg.hom ⊗≫ 𝟙 (aI0 ≫ s1o) : t3 ≫ aI ⟶ aI0 ≫ s1o) = 𝟙 (t3 ≫ aI) ⊗≫ tY.hom ▷ (aI) ⊗≫ aNm.hom ⊗≫ (aI0) ◁ uS.hom ⊗≫ 𝟙 (aI0 ≫ s1o)) :
    (𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ aNg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) : S0 ⟶ c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) =
      𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ aNm.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ uS.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by
  calc 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ aNg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5)
      = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (𝟙 (t3 ≫ aI) ⊗≫ aNg.hom ⊗≫ 𝟙 (aI0 ≫ s1o)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (𝟙 (t3 ≫ aI) ⊗≫ tY.hom ▷ (aI) ⊗≫ aNm.hom ⊗≫ (aI0) ◁ uS.hom ⊗≫ 𝟙 (aI0 ≫ s1o)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by rw [hNg]
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ aNm.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ uS.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
