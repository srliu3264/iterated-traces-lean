import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), junction J6 of the pre cells: five tools of the pasting chain (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), junction J6 of region T2-B5`, part `TetraRight/BackPreFrontBot/PastingTools`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"). The statements
are the agent's.

Five lemmas in a bare bicategory `C` (free letters, free isomorphisms between words, the facts used as hypotheses) that turn landed
facts into the forms in which the pasting chain of junction J6 (`tetraRightBackPre_viaFront_eq_bot`, `TetraRight/BackPreFrontBot`)
uses them. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_j6.py`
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

/-- **The modification axiom of the unit of `a`, with the cell of `a` inverted** (bare bicategory). Letters: `h1o = (U ⊗ U) ⊗ h`, `hA`, `hA2` the units of `a` at the source and at the target of `h`, `asNh`, `aNh` the pseudonaturality cells of `a`, `a•` at `(U, U, h)`. `hE`: the modification axiom. Then the inverse cell of `a` followed by the inverse unit at the target is the cell of `a•` followed by the inverse unit at the source. -/
theorem tetraRightBackPreFrontBot_mate_unit {o12 o4 o13 o14 : C}
    {A1 : o12 ⟶ o4}
    {A1i : o4 ⟶ o12}
    {r1 : o4 ⟶ o13}
    {h1o : o12 ⟶ o14}
    {A2 : o14 ⟶ o13}
    {A2i : o13 ⟶ o14}
    (asNh : h1o ≫ A2 ≅ A1 ≫ r1)
    (hA2 : 𝟙 o14 ≅ A2 ≫ A2i)
    (aNh : r1 ≫ A2i ≅ A1i ≫ h1o)
    (hA : 𝟙 o12 ≅ A1 ≫ A1i)
    (hE : (𝟙 (h1o) ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ 𝟙 (A1 ≫ A1i ≫ h1o) : h1o ⟶ A1 ≫ A1i ≫ h1o) = 𝟙 (h1o) ⊗≫ hA.hom ▷ (h1o) ⊗≫ 𝟙 (A1 ≫ A1i ≫ h1o)) :
    (𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ 𝟙 (h1o) : A1 ≫ r1 ≫ A2i ⟶ h1o) =
      𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by
  have hLeft : (𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) : A1 ≫ r1 ≫ A2i ⟶ h1o) =
      𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ 𝟙 (h1o) := by
    calc 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o)
        = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (𝟙 (h1o) ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ 𝟙 (A1 ≫ A1i ≫ h1o)) ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by bicategory
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (𝟙 (h1o) ⊗≫ hA.hom ▷ (h1o) ⊗≫ 𝟙 (A1 ≫ A1i ≫ h1o)) ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by rw [hE]
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (hA.hom ≫ hA.inv) ▷ (h1o) ⊗≫ 𝟙 (h1o) := by bicategory
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (𝟙 (𝟙 o12)) ▷ (h1o) ⊗≫ 𝟙 (h1o) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ 𝟙 (h1o) := by bicategory
  have hRight : (𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) : A1 ≫ r1 ≫ A2i ⟶ h1o) =
      𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by
    calc 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ hA2.inv ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o)
        = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ (hA2.inv ≫ hA2.hom) ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by bicategory
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ asNh.inv ▷ (A2i) ⊗≫ (h1o) ◁ (𝟙 (A2 ≫ A2i)) ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (asNh.inv ≫ asNh.hom) ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by bicategory
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (𝟙 (A1 ≫ r1)) ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (A1 ≫ r1 ≫ A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ hA.inv ▷ (h1o) ⊗≫ 𝟙 (h1o) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The prism with its first square on the other side** (bare bicategory). Letters: `pRE`, `pRD` a pentagon cell at the target and at the source of a 1-cell `g` in its last slot, `wL`, `aNm`, `wR` the three naturality squares of its source word, `aNh`, `aNBp` the two of its target word. `hPrism`: the modification axiom of the pentagon cell. Then `wL⁻¹` followed by the pentagon cell at the target and the two squares is the two remaining squares followed by the pentagon cell at the source. -/
theorem tetraRightBackPreFrontBot_prism_inv {o4 o5 o6 o2 o11 o9 o10 o12 o13 o14 : C}
    {t2 : o4 ⟶ o5}
    {aI : o6 ⟶ o2}
    {aI0 : o5 ⟶ o11}
    {kp : o11 ⟶ o9}
    {k2p : o2 ⟶ o10}
    {A1i : o4 ⟶ o12}
    {e1 : o12 ⟶ o9}
    {r1 : o4 ⟶ o13}
    {r2 : o13 ⟶ o6}
    {h1o : o12 ⟶ o14}
    {A2i : o13 ⟶ o14}
    {e2 : o14 ⟶ o10}
    {rr : o5 ⟶ o6}
    {ss : o11 ⟶ o2}
    {yy : o9 ⟶ o10}
    (wL : r1 ≫ r2 ≅ t2 ≫ rr)
    (pRE : r2 ≫ aI ≫ k2p ≅ A2i ≫ e2)
    (aNh : r1 ≫ A2i ≅ A1i ≫ h1o)
    (aNBp : h1o ≫ e2 ≅ e1 ≫ yy)
    (aNm : rr ≫ aI ≅ aI0 ≫ ss)
    (wR : ss ≫ k2p ≅ kp ≫ yy)
    (pRD : t2 ≫ aI0 ≫ kp ≅ A1i ≫ e1)
    (hPrism : (𝟙 (r1 ≫ r2 ≫ aI ≫ k2p) ⊗≫ (r1) ◁ pRE.hom ⊗≫ aNh.hom ▷ (e2) ⊗≫ (A1i) ◁ aNBp.hom ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) : r1 ≫ r2 ≫ aI ≫ k2p ⟶ A1i ≫ e1 ≫ yy) = 𝟙 (r1 ≫ r2 ≫ aI ≫ k2p) ⊗≫ wL.hom ▷ (aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy)) :
    (𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ wL.inv ▷ (aI ≫ k2p) ⊗≫ (r1) ◁ pRE.hom ⊗≫ aNh.hom ▷ (e2) ⊗≫ (A1i) ◁ aNBp.hom ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) : t2 ≫ rr ≫ aI ≫ k2p ⟶ A1i ≫ e1 ≫ yy) =
      𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) := by
  calc 𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ wL.inv ▷ (aI ≫ k2p) ⊗≫ (r1) ◁ pRE.hom ⊗≫ aNh.hom ▷ (e2) ⊗≫ (A1i) ◁ aNBp.hom ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy)
      = 𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ wL.inv ▷ (aI ≫ k2p) ⊗≫ (𝟙 (r1 ≫ r2 ≫ aI ≫ k2p) ⊗≫ (r1) ◁ pRE.hom ⊗≫ aNh.hom ▷ (e2) ⊗≫ (A1i) ◁ aNBp.hom ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy)) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) := by bicategory
    _ = 𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ wL.inv ▷ (aI ≫ k2p) ⊗≫ (𝟙 (r1 ≫ r2 ≫ aI ≫ k2p) ⊗≫ wL.hom ▷ (aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy)) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) := by rw [hPrism]
    _ = 𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ (wL.inv ≫ wL.hom) ▷ (aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) := by bicategory
    _ = 𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ (𝟙 (t2 ≫ rr)) ▷ (aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (t2 ≫ rr ≫ aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) := by bicategory

/-- **The modification axiom of a whiskered counit, as an insertion** (bare bicategory). Letters: `eC2`, `eC` the counits `ε ⊗ U` at the target and at the source of `g`, `wR`, `wRp` the squares of the two factors. `hC0`: the modification axiom. Then inserting the pair behind `ss` by the inverse counit at the target and carrying both factors across is inserting it in front by the inverse counit at the source. -/
theorem tetraRightBackPreFrontBot_counit_insert {o11 o9 o10 o2 : C}
    {kp : o11 ⟶ o9}
    {k : o9 ⟶ o11}
    {k2 : o10 ⟶ o2}
    {k2p : o2 ⟶ o10}
    {ss : o11 ⟶ o2}
    {yy : o9 ⟶ o10}
    (eC2 : k2p ≫ k2 ≅ 𝟙 o2)
    (wR : ss ≫ k2p ≅ kp ≫ yy)
    (wRp : yy ≫ k2 ≅ k ≫ ss)
    (eC : kp ≫ k ≅ 𝟙 o11)
    (hC0 : (𝟙 (ss ≫ k2p ≫ k2) ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ 𝟙 (ss) : ss ≫ k2p ≫ k2 ⟶ ss) = 𝟙 (ss ≫ k2p ≫ k2) ⊗≫ (ss) ◁ eC2.hom ⊗≫ 𝟙 (ss)) :
    (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ 𝟙 (kp ≫ k ≫ ss) : ss ⟶ kp ≫ k ≫ ss) =
      𝟙 (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by
  have hLeft : (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) : ss ⟶ kp ≫ k ≫ ss) =
      𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by
    calc 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss)
        = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ (eC.hom ≫ eC.inv) ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by bicategory
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ (𝟙 (kp ≫ k)) ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by bicategory
  have hRight : (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) : ss ⟶ kp ≫ k ≫ ss) =
      𝟙 (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by
    calc 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss)
        = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ (𝟙 (ss ≫ k2p ≫ k2) ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ 𝟙 (ss)) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by bicategory
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ (𝟙 (ss ≫ k2p ≫ k2) ⊗≫ (ss) ◁ eC2.hom ⊗≫ 𝟙 (ss)) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by rw [hC0]
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ (eC2.inv ≫ eC2.hom) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by bicategory
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ (𝟙 (𝟙 o2)) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The square of `a ⊗ U` at identities is the interchange, with the unit constraints on the other side** (bare bicategory). Letters: `wRp` the square, `bI` the interchange, `uR`, `uLi`, `uT`, `tILB` unit constraints of `⊗`. `c7`: the square is the interchange between the nested unit constraints; `u2`: the inverse right nest in two layers. -/
theorem tetraRightBackPreFrontBot_interchange_unit {o9 o10 o11 o2 : C}
    {c4 : o9 ⟶ o10}
    {s1 : o11 ⟶ o2}
    {k : o9 ⟶ o11}
    {k2 : o10 ⟶ o2}
    {c4o : o9 ⟶ o10}
    {ss : o11 ⟶ o2}
    {yy : o9 ⟶ o10}
    (wRp : yy ≫ k2 ≅ k ≫ ss)
    (uLi : s1 ≅ ss)
    (bI : c4 ≫ k2 ≅ k ≫ s1)
    (uR : c4 ≅ yy)
    (uT : yy ≅ c4o)
    (tILB : c4o ≅ c4)
    (c7 : (𝟙 (c4 ≫ k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ 𝟙 (k ≫ ss) : c4 ≫ k2 ⟶ k ≫ ss) = 𝟙 (c4 ≫ k2) ⊗≫ bI.hom ⊗≫ (k) ◁ uLi.hom ⊗≫ 𝟙 (k ≫ ss))
    (u2 : (𝟙 (yy) ⊗≫ uR.inv ⊗≫ 𝟙 (c4) : yy ⟶ c4) = 𝟙 (yy) ⊗≫ uT.hom ⊗≫ tILB.hom ⊗≫ 𝟙 (c4)) :
    (𝟙 (yy ≫ k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) : yy ≫ k2 ⟶ c4 ≫ k2) =
      𝟙 (yy ≫ k2) ⊗≫ uT.hom ▷ (k2) ⊗≫ tILB.hom ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2) := by
  have hLeft : (𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) : yy ≫ k2 ⟶ c4 ≫ k2) =
      𝟙 (yy ≫ k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by
    calc 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2)
        = 𝟙 (yy ≫ k2) ⊗≫ (uR.inv ≫ uR.hom) ▷ (k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
      _ = 𝟙 (yy ≫ k2) ⊗≫ (𝟙 (yy)) ▷ (k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (yy ≫ k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
  have hRight : (𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) : yy ≫ k2 ⟶ c4 ≫ k2) =
      𝟙 (yy ≫ k2) ⊗≫ uT.hom ▷ (k2) ⊗≫ tILB.hom ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2) := by
    calc 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2)
        = 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ (𝟙 (c4 ≫ k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ 𝟙 (k ≫ ss)) ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
      _ = 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ (𝟙 (c4 ≫ k2) ⊗≫ bI.hom ⊗≫ (k) ◁ uLi.hom ⊗≫ 𝟙 (k ≫ ss)) ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by rw [c7]
      _ = 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ bI.hom ⊗≫ (k) ◁ (uLi.hom ≫ uLi.inv) ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
      _ = 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ bI.hom ⊗≫ (k) ◁ (𝟙 (s1)) ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ (bI.hom ≫ bI.inv) ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
      _ = 𝟙 (yy ≫ k2) ⊗≫ uR.inv ▷ (k2) ⊗≫ (𝟙 (c4 ≫ k2)) ⊗≫ 𝟙 (c4 ≫ k2) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (yy ≫ k2) ⊗≫ (𝟙 (yy) ⊗≫ uR.inv ⊗≫ 𝟙 (c4)) ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
      _ = 𝟙 (yy ≫ k2) ⊗≫ (𝟙 (yy) ⊗≫ uT.hom ⊗≫ tILB.hom ⊗≫ 𝟙 (c4)) ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2) := by rw [u2]
      _ = 𝟙 (yy ≫ k2) ⊗≫ uT.hom ▷ (k2) ⊗≫ tILB.hom ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The whiskered counit of `a` passes `g` by the interchange** (bare bicategory). Letters as in the three lemmas above. Then the inverse counit at the target, the square of `a• ⊗ U` and the unit constraints are: the unit constraints, the inverse counit at the source and the inverse interchange. -/
theorem tetraRightBackPreFrontBot_counit_interchange {o9 o10 o11 o2 : C}
    {c4 : o9 ⟶ o10}
    {s1o : o11 ⟶ o2}
    {s1 : o11 ⟶ o2}
    {kp : o11 ⟶ o9}
    {k : o9 ⟶ o11}
    {k2 : o10 ⟶ o2}
    {k2p : o2 ⟶ o10}
    {c4o : o9 ⟶ o10}
    {ss : o11 ⟶ o2}
    {yy : o9 ⟶ o10}
    (eC2 : k2p ≫ k2 ≅ 𝟙 o2)
    (wR : ss ≫ k2p ≅ kp ≫ yy)
    (uT : yy ≅ c4o)
    (tILB : c4o ≅ c4)
    (uS : ss ≅ s1o)
    (tILg : s1o ≅ s1)
    (eC : kp ≫ k ≅ 𝟙 o11)
    (bI : c4 ≫ k2 ≅ k ≫ s1)
    (wRp : yy ≫ k2 ≅ k ≫ ss)
    (uLi : s1 ≅ ss)
    (hCi : (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ 𝟙 (kp ≫ k ≫ ss) : ss ⟶ kp ≫ k ≫ ss) = 𝟙 (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss))
    (c7p : (𝟙 (yy ≫ k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2) : yy ≫ k2 ⟶ c4 ≫ k2) = 𝟙 (yy ≫ k2) ⊗≫ uT.hom ▷ (k2) ⊗≫ tILB.hom ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2))
    (u1 : (𝟙 (ss) ⊗≫ uLi.inv ⊗≫ 𝟙 (s1) : ss ⟶ s1) = 𝟙 (ss) ⊗≫ uS.hom ⊗≫ tILg.hom ⊗≫ 𝟙 (s1)) :
    (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ (uT.hom ▷ (k2)) ⊗≫ (kp) ◁ (tILB.hom ▷ (k2)) ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) : ss ⟶ kp ≫ c4 ≫ k2) =
      𝟙 (ss) ⊗≫ uS.hom ⊗≫ tILg.hom ⊗≫ eC.inv ▷ (s1) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by
  have hLeft : (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ (kp ≫ k) ◁ uLi.inv ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) : ss ⟶ kp ≫ c4 ≫ k2) =
      𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ (uT.hom ▷ (k2)) ⊗≫ (kp) ◁ (tILB.hom ▷ (k2)) ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by
    calc 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ (kp ≫ k) ◁ uLi.inv ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2)
        = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ (𝟙 (yy ≫ k2) ⊗≫ wRp.hom ⊗≫ (k) ◁ uLi.inv ⊗≫ bI.inv ⊗≫ 𝟙 (c4 ≫ k2)) ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by bicategory
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ (𝟙 (yy ≫ k2) ⊗≫ uT.hom ▷ (k2) ⊗≫ tILB.hom ▷ (k2) ⊗≫ 𝟙 (c4 ≫ k2)) ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by rw [c7p]
      _ = 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ (uT.hom ▷ (k2)) ⊗≫ (kp) ◁ (tILB.hom ▷ (k2)) ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by bicategory
  have hRight : (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ (kp ≫ k) ◁ uLi.inv ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) : ss ⟶ kp ≫ c4 ≫ k2) =
      𝟙 (ss) ⊗≫ uS.hom ⊗≫ tILg.hom ⊗≫ eC.inv ▷ (s1) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by
    calc 𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ (kp ≫ k) ◁ uLi.inv ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2)
        = 𝟙 (ss) ⊗≫ (𝟙 (ss) ⊗≫ (ss) ◁ eC2.inv ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ 𝟙 (kp ≫ k ≫ ss)) ⊗≫ (kp ≫ k) ◁ uLi.inv ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by bicategory
      _ = 𝟙 (ss) ⊗≫ (𝟙 (ss) ⊗≫ eC.inv ▷ (ss) ⊗≫ 𝟙 (kp ≫ k ≫ ss)) ⊗≫ (kp ≫ k) ◁ uLi.inv ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by rw [hCi]
      _ = 𝟙 (ss) ⊗≫ (eC.inv ▷ (ss) ≫ (kp ≫ k) ◁ uLi.inv) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by bicategory
      _ = 𝟙 (ss) ⊗≫ ((𝟙 o11) ◁ uLi.inv ≫ eC.inv ▷ (s1)) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by rw [← whisker_exchange eC.inv uLi.inv]
      _ = 𝟙 (ss) ⊗≫ (𝟙 (ss) ⊗≫ uLi.inv ⊗≫ 𝟙 (s1)) ⊗≫ eC.inv ▷ (s1) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by bicategory
      _ = 𝟙 (ss) ⊗≫ (𝟙 (ss) ⊗≫ uS.hom ⊗≫ tILg.hom ⊗≫ 𝟙 (s1)) ⊗≫ eC.inv ▷ (s1) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by rw [u1]
      _ = 𝟙 (ss) ⊗≫ uS.hom ⊗≫ tILg.hom ⊗≫ eC.inv ▷ (s1) ⊗≫ (kp) ◁ bI.inv ⊗≫ 𝟙 (kp ≫ c4 ≫ k2) := by bicategory
  exact hLeft.symm.trans hRight

end Pasting

end BraidedMonoidalBicategory

end Cattrace
