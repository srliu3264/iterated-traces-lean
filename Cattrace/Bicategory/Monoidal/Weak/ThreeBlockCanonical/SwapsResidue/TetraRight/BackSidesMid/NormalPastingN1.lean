import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region B3b (the intermediate chain of the lower back is the normal form): the pasting chain, segment N1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region T2-B3b`, part `TetraRight/BackSidesMid/NormalPastingN1`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"). The statements
are the agent's.

One segment of the pasting chain of region B3b (`tetraRightBackBotMid_eq_normal`, `TetraRight/BackSidesMid`), in a bare bicategory
`C` (free letters, free isomorphisms between words, the facts used as hypotheses); the segments compose in
`TetraRight/BackSidesMid/NormalPastingChain`. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_b3b.py`
with `gen/pathkit.py`, `gen/pathgen.py` (every move: `bicategory` to a focused form of the composite, then one `rw`).

Letters (instantiated in `TetraRight/BackSidesMid/NormalHom` at the six strands; `g = a•_{X',X,Y'} : D ⟶ EY`, `f = a_{Y,Z',Z} : W ⟶ YE` with `D = X' ⊗ Bx`,
`EY = Ex ⊗ Y'`, `W = By ⊗ Z`, `YE = Y ⊗ Ez`): `S0 ≫ bb ≫ w1 ≫ w2 ≫ w3` the source word (`S0` the left frame with `a_{YE,Ex,Y'}`, `bb = b_{YE,EY}`,
`w1 ≫ w2 ≫ w3` the right frame); `P` the first eleven cells of the lower pre cell (one cell) and `A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI` the word behind them;
`m·`, `m·p` the source words of `Ξ` at `EY` and at `D`; `bD = b_{YE,D}`, `bW = b_{W,D}`, `bE = b_{W,EY}`; `k`, `kp`, `k2` and `q1`, `kl` the letters
`f ⊗ U`, `a•_{Y,Z',Z} ⊗ U` in front of and `U ⊗ f`, `U ⊗ a•_{Y,Z',Z}` behind the braidings; `s1`, `s1o`, `c4` and `gY`, `gYo`, `p4` the letters `U ⊗ g`
and `g ⊗ U`; `c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3` the target word. Cells: `Xi`, `Xi2` the cells `Ξ`; `srcNat` the pseudonaturality cell of the
source word of `Ξ`; `bn·`, `b·` pseudonaturality cells of `b`; `aN·` those of `a•`; `eX`, `eK`, `eC` counits, `hX` a unit; `bI`, `bI2` the
interchanges of `f` and `g`; `tI·` unit constraints of `⊗`; `G3` the three cells of the unit of `a` at `(X', Bx, Y)`, `Fr` the front cell and
`TL` the two tail cells of the right link (cells of both sides as they stand).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, region B3b of the lower back of T2: the normal form, segment 1** (bare bicategory; generated calc chain, `gen/pathkit.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 15 cells is brought to one of 13 cells by 4 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hUR`, `hI0`). -/
theorem tetraRightBackBotMidNormal_pasting_n1 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 : C}
    {S0 : o1 ⟶ o2}
    {bb : o2 ⟶ o3}
    {w1 : o3 ⟶ o4}
    {w2 : o4 ⟶ o5}
    {w3 : o5 ⟶ o6}
    {A0 : o1 ⟶ o7}
    {t1 : o7 ⟶ o8}
    {t2 : o8 ⟶ o9}
    {t3 : o9 ⟶ o10}
    {aI : o10 ⟶ o2}
    {v : o15 ⟶ o4}
    {aI0 : o9 ⟶ o16}
    {bD : o16 ⟶ o17}
    {wD : o17 ⟶ o15}
    {q3 : o15 ⟶ o18}
    {x2 : o18 ⟶ o5}
    {q1 : o19 ⟶ o17}
    {kp : o16 ⟶ o20}
    {bW : o20 ⟶ o19}
    {c1 : o1 ⟶ o21}
    {c2 : o21 ⟶ o22}
    {c3 : o22 ⟶ o20}
    {p4 : o19 ⟶ o23}
    {tg2 : o23 ⟶ o24}
    {tg3 : o24 ⟶ o6}
    {s1o : o16 ⟶ o2}
    {s1 : o16 ⟶ o2}
    {k : o20 ⟶ o16}
    {c4 : o20 ⟶ o25}
    {k2 : o25 ⟶ o2}
    {c5 : o25 ⟶ o2}
    {bE : o25 ⟶ o23}
    {p5 : o23 ⟶ o3}
    {p5p : o23 ⟶ o3}
    {gY : o17 ⟶ o3}
    {gYo : o17 ⟶ o3}
    (P : S0 ≅ A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI)
    (aNg : t3 ≫ aI ≅ aI0 ≫ s1o)
    (tILg : s1o ≅ s1)
    (eC : kp ≫ k ≅ 𝟙 o16)
    (Fr : A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≅ c1 ≫ c2 ≫ c3)
    (bI : c4 ≫ k2 ≅ k ≫ s1)
    (tIRa : c5 ≅ k2)
    (bF : c5 ≫ bb ≅ bE ≫ p5)
    (bG : c4 ≫ bE ≅ bW ≫ p4)
    (tILp : p5 ≅ p5p)
    (bI2 : q1 ≫ gY ≅ p4 ≫ p5p)
    (tIRg : gYo ≅ gY)
    (aNG : gYo ≫ w1 ≅ wD ≫ v)
    (G3 : v ≫ w2 ≅ q3 ≫ x2)
    (TL : q1 ≫ wD ≫ q3 ≫ x2 ≫ w3 ≅ p4 ≫ tg2 ≫ tg3)
    (bNg : s1 ≫ bb ≅ bD ≫ gY)
    (bnA : k ≫ bD ≅ bW ≫ q1)
    (bFp : k2 ≫ bb ≅ bE ≫ p5p)
    (hUR : (𝟙 (k2 ≫ bb) ⊗≫ tIRa.inv ▷ (bb) ⊗≫ bF.hom ⊗≫ (bE) ◁ tILp.hom ⊗≫ 𝟙 (bE ≫ p5p) : k2 ≫ bb ⟶ bE ≫ p5p) = 𝟙 (k2 ≫ bb) ⊗≫ bFp.hom ⊗≫ 𝟙 (bE ≫ p5p))
    (hI0 : (𝟙 (c4 ≫ k2 ≫ bb) ⊗≫ (c4) ◁ bFp.hom ⊗≫ bG.hom ▷ (p5p) ⊗≫ (bW) ◁ bI2.inv ⊗≫ 𝟙 (bW ≫ q1 ≫ gY) : c4 ≫ k2 ≫ bb ⟶ bW ≫ q1 ≫ gY) = 𝟙 (c4 ≫ k2 ≫ bb) ⊗≫ bI.hom ▷ (bb) ⊗≫ (k) ◁ bNg.hom ⊗≫ bnA.hom ▷ (gY) ⊗≫ 𝟙 (bW ≫ q1 ≫ gY)) :
    (𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (k ≫ s1 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ (tIRa.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ (bF.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ (bG.hom ▷ (p5 ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4) ◁ (tILp.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) : S0 ≫ bb ≫ w1 ≫ w2 ≫ w3 ⟶ c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) =
      𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bNg.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (gY ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by
  calc 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (k ≫ s1 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ (tIRa.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ (bF.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ (bG.hom ▷ (p5 ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4) ◁ (tILp.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3)
      = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (Fr.hom ▷ (k ≫ s1 ≫ bb) ≫ (c1 ≫ c2 ≫ c3) ◁ (𝟙 (k ≫ s1 ≫ bb) ⊗≫ bI.inv ▷ (bb) ⊗≫ (c4) ◁ (tIRa.inv ▷ (bb)) ⊗≫ (c4) ◁ bF.hom ⊗≫ bG.hom ▷ (p5) ⊗≫ (bW ≫ p4) ◁ tILp.hom ⊗≫ (bW) ◁ bI2.inv ⊗≫ (bW ≫ q1) ◁ tIRg.inv ⊗≫ 𝟙 (bW ≫ q1 ≫ gYo) : k ≫ s1 ≫ bb ⟶ bW ≫ q1 ≫ gYo)) ▷ (w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ ((A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (𝟙 (k ≫ s1 ≫ bb) ⊗≫ bI.inv ▷ (bb) ⊗≫ (c4) ◁ (tIRa.inv ▷ (bb)) ⊗≫ (c4) ◁ bF.hom ⊗≫ bG.hom ▷ (p5) ⊗≫ (bW ≫ p4) ◁ tILp.hom ⊗≫ (bW) ◁ bI2.inv ⊗≫ (bW ≫ q1) ◁ tIRg.inv ⊗≫ 𝟙 (bW ≫ q1 ≫ gYo) : k ≫ s1 ≫ bb ⟶ bW ≫ q1 ≫ gYo) ≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo)) ▷ (w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [← whisker_exchange Fr.hom (𝟙 (k ≫ s1 ≫ bb) ⊗≫ bI.inv ▷ (bb) ⊗≫ (c4) ◁ (tIRa.inv ▷ (bb)) ⊗≫ (c4) ◁ bF.hom ⊗≫ bG.hom ▷ (p5) ⊗≫ (bW ≫ p4) ◁ tILp.hom ⊗≫ (bW) ◁ bI2.inv ⊗≫ (bW ≫ q1) ◁ tIRg.inv ⊗≫ 𝟙 (bW ≫ q1 ≫ gYo) : k ≫ s1 ≫ bb ⟶ bW ≫ q1 ≫ gYo)]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ c4) ◁ (tIRa.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ c4) ◁ (bF.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ ((bG.hom ▷ (p5) ≫ (bW ≫ p4) ◁ tILp.hom) ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ c4) ◁ (tIRa.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ c4) ◁ (bF.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (((c4 ≫ bE) ◁ tILp.hom ≫ bG.hom ▷ (p5p)) ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [← whisker_exchange bG.hom tILp.hom]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ c4) ◁ ((𝟙 (k2 ≫ bb) ⊗≫ tIRa.inv ▷ (bb) ⊗≫ bF.hom ⊗≫ (bE) ◁ tILp.hom ⊗≫ 𝟙 (bE ≫ p5p)) ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bG.hom ▷ (p5p ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ c4) ◁ ((𝟙 (k2 ≫ bb) ⊗≫ bFp.hom ⊗≫ 𝟙 (bE ≫ p5p)) ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bG.hom ▷ (p5p ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [hUR]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ ((𝟙 (c4 ≫ k2 ≫ bb) ⊗≫ (c4) ◁ bFp.hom ⊗≫ bG.hom ▷ (p5p) ⊗≫ (bW) ◁ bI2.inv ⊗≫ 𝟙 (bW ≫ q1 ≫ gY)) ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ ((𝟙 (c4 ≫ k2 ≫ bb) ⊗≫ bI.hom ▷ (bb) ⊗≫ (k) ◁ bNg.hom ⊗≫ bnA.hom ▷ (gY) ⊗≫ 𝟙 (bW ≫ q1 ≫ gY)) ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [hI0]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bI.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bNg.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (gY ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
