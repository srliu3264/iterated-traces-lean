import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), junction J6 of the pre cells: the pasting chain, segment V1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), junction J6 of region T2-B5`, part `TetraRight/BackPreFrontBot/PastingV1`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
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

/-- **Pasting, junction J6 of the pre cells of T2: the via-front form, segment 1** (bare bicategory; generated calc chain, `gen/pathkit.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 15 cells is brought to one of 14 cells by 4 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hWL`, `hMateU`). -/
theorem tetraRightBackPreFrontBot_pasting_v1 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o12 o13 o14 : C}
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
    {k2 : o10 ⟶ o2}
    {k2p : o2 ⟶ o10}
    {d1o : o1 ⟶ o12}
    {A1 : o12 ⟶ o4}
    {d1 : o1 ⟶ o12}
    {A1i : o4 ⟶ o12}
    {e1 : o12 ⟶ o9}
    {T23 : o4 ⟶ o6}
    {T23p : o4 ⟶ o6}
    {r1 : o4 ⟶ o13}
    {r2 : o13 ⟶ o6}
    {h1o : o12 ⟶ o14}
    {A2 : o14 ⟶ o13}
    {A2i : o13 ⟶ o14}
    {h1 : o12 ⟶ o14}
    {e2 : o14 ⟶ o10}
    {c4o : o9 ⟶ o10}
    {rr : o5 ⟶ o6}
    (P : S0 ≅ A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI)
    (tLCa : t2 ≫ t3 ≅ T23)
    (V13 : T23 ≅ T23p)
    (tLCb : r1 ≫ r2 ≅ T23p)
    (asNf : d1o ≫ A1 ≅ A0 ≫ t1)
    (tILf : d1o ≅ d1)
    (asNh : h1o ≫ A2 ≅ A1 ≫ r1)
    (tILh : h1o ≅ h1)
    (eC2 : k2p ≫ k2 ≅ 𝟙 o2)
    (pRE : r2 ≫ aI ≫ k2p ≅ A2i ≫ e2)
    (hA2 : 𝟙 o14 ≅ A2 ≫ A2i)
    (aNB : h1 ≫ e2 ≅ e1 ≫ c4o)
    (tILB : c4o ≅ c4)
    (pCD : c1 ≫ c2 ≫ c3 ≅ d1 ≫ e1)
    (tIRa : c5 ≅ k2)
    (tY : t3 ≅ rr)
    (wL : r1 ≫ r2 ≅ t2 ≫ rr)
    (aNh : r1 ≫ A2i ≅ A1i ≫ h1o)
    (hA : 𝟙 o12 ≅ A1 ≫ A1i)
    (hWL : (𝟙 (t2 ≫ t3) ⊗≫ tLCa.hom ⊗≫ V13.hom ⊗≫ tLCb.inv ⊗≫ 𝟙 (r1 ≫ r2) : t2 ≫ t3 ⟶ r1 ≫ r2) = 𝟙 (t2 ≫ t3) ⊗≫ (t2) ◁ tY.hom ⊗≫ wL.inv ⊗≫ 𝟙 (r1 ≫ r2))
    (hMateU : (𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ 𝟙 (h1o) : A1 ≫ r1 ≫ A2i ⟶ h1o) = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o)) :
    (𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1) ◁ (tLCa.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (V13.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (tLCb.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ (tILh.hom ▷ (A2 ≫ r2 ≫ aI)) ⊗≫ (d1 ≫ h1 ≫ A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ h1 ≫ A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ h1) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) : S0 ⟶ c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) =
      𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1 ≫ A1 ≫ r1 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ A1 ≫ r1) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ A1) ◁ (aNh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (hA.inv ▷ (h1o ≫ e2 ≫ k2)) ⊗≫ (d1) ◁ (tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by
  calc 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1) ◁ (tLCa.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (V13.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (tLCb.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ (tILh.hom ▷ (A2 ≫ r2 ≫ aI)) ⊗≫ (d1 ≫ h1 ≫ A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ h1 ≫ A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ h1) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5)
      = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1) ◁ ((𝟙 (t2 ≫ t3) ⊗≫ tLCa.hom ⊗≫ V13.hom ⊗≫ tLCb.inv ⊗≫ 𝟙 (r1 ≫ r2)) ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ (tILh.hom ▷ (A2 ≫ r2 ≫ aI)) ⊗≫ (d1 ≫ h1 ≫ A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ h1 ≫ A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ h1) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1) ◁ ((𝟙 (t2 ≫ t3) ⊗≫ (t2) ◁ tY.hom ⊗≫ wL.inv ⊗≫ 𝟙 (r1 ≫ r2)) ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ (tILh.hom ▷ (A2 ≫ r2 ≫ aI)) ⊗≫ (d1 ≫ h1 ≫ A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ h1 ≫ A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ h1) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by rw [hWL]
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ (tILh.hom ▷ (A2 ≫ r2 ≫ aI) ≫ (h1) ◁ (𝟙 (A2 ≫ r2 ≫ aI) ⊗≫ (A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ hA2.inv ▷ (e2 ≫ k2) ⊗≫ 𝟙 (e2 ≫ k2) : A2 ≫ r2 ≫ aI ⟶ e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ ((h1o) ◁ (𝟙 (A2 ≫ r2 ≫ aI) ⊗≫ (A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ hA2.inv ▷ (e2 ≫ k2) ⊗≫ 𝟙 (e2 ≫ k2) : A2 ≫ r2 ≫ aI ⟶ e2 ≫ k2) ≫ tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by rw [← whisker_exchange tILh.hom (𝟙 (A2 ≫ r2 ≫ aI) ⊗≫ (A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ hA2.inv ▷ (e2 ≫ k2) ⊗≫ 𝟙 (e2 ≫ k2) : A2 ≫ r2 ≫ aI ⟶ e2 ≫ k2)]
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI) ≫ (h1o ≫ A2) ◁ (𝟙 (r2 ≫ aI) ⊗≫ (r2 ≫ aI) ◁ eC2.inv ⊗≫ pRE.hom ▷ (k2) ⊗≫ 𝟙 (A2i ≫ e2 ≫ k2) : r2 ≫ aI ⟶ A2i ≫ e2 ≫ k2)) ⊗≫ (d1 ≫ h1o) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ ((A1 ≫ r1) ◁ (𝟙 (r2 ≫ aI) ⊗≫ (r2 ≫ aI) ◁ eC2.inv ⊗≫ pRE.hom ▷ (k2) ⊗≫ 𝟙 (A2i ≫ e2 ≫ k2) : r2 ≫ aI ⟶ A2i ≫ e2 ≫ k2) ≫ asNh.inv ▷ (A2i ≫ e2 ≫ k2)) ⊗≫ (d1 ≫ h1o) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by rw [← whisker_exchange asNh.inv (𝟙 (r2 ≫ aI) ⊗≫ (r2 ≫ aI) ◁ eC2.inv ⊗≫ pRE.hom ▷ (k2) ⊗≫ 𝟙 (A2i ≫ e2 ≫ k2) : r2 ≫ aI ⟶ A2i ≫ e2 ≫ k2)]
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1 ≫ A1 ≫ r1 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ A1 ≫ r1) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1) ◁ ((𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ 𝟙 (h1o)) ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1 ≫ A1 ≫ r1 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ A1 ≫ r1) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1) ◁ ((𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o)) ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by rw [hMateU]
    _ = 𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (tY.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (wL.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1 ≫ A1 ≫ r1 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ A1 ≫ r1) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ A1) ◁ (aNh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (hA.inv ▷ (h1o ≫ e2 ≫ k2)) ⊗≫ (d1) ◁ (tILh.hom ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
