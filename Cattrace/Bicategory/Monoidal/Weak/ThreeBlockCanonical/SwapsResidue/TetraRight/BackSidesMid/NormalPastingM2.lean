import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region B3b (the intermediate chain of the lower back is the normal form): the pasting chain, segment M2 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region T2-B3b`, part `TetraRight/BackSidesMid/NormalPastingM2`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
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

/-- **Pasting, region B3b of the lower back of T2: the intermediate chain, segment 2** (bare bicategory; generated calc chain, `gen/pathkit.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 9 cells is brought to one of 9 cells by 3 moves (`whisker_exchange`, cancellations of a cell against its inverse). -/
theorem tetraRightBackBotMidNormal_pasting_m2 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 : C}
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
    {k : o20 ⟶ o16}
    {gYo : o17 ⟶ o3}
    (P : S0 ≅ A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI)
    (aNg : t3 ≫ aI ≅ aI0 ≫ s1o)
    (bUU : s1o ≫ bb ≅ bD ≫ gYo)
    (aNG : gYo ≫ w1 ≅ wD ≫ v)
    (G3 : v ≫ w2 ≅ q3 ≫ x2)
    (eC : kp ≫ k ≅ 𝟙 o16)
    (bnA : k ≫ bD ≅ bW ≫ q1)
    (Fr : A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≅ c1 ≫ c2 ≫ c3)
    (TL : q1 ≫ wD ≫ q3 ≫ x2 ≫ w3 ≅ p4 ≫ tg2 ≫ tg3) :
    (𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (bD ≫ wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) : S0 ≫ bb ≫ w1 ≫ w2 ≫ w3 ⟶ c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) =
      𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (gYo ≫ w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by
  calc 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (bD ≫ wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3)
      = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (((𝟙 o16) ◁ (𝟙 (s1o ≫ bb ≫ w1 ≫ w2) ⊗≫ bUU.hom ▷ (w1 ≫ w2) ⊗≫ (bD) ◁ (aNG.hom ▷ (w2)) ⊗≫ (bD ≫ wD) ◁ G3.hom ⊗≫ 𝟙 (bD ≫ wD ≫ q3 ≫ x2) : s1o ≫ bb ≫ w1 ≫ w2 ⟶ bD ≫ wD ≫ q3 ≫ x2) ≫ eC.inv ▷ (bD ≫ wD ≫ q3 ≫ x2)) ▷ (w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ ((eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2) ≫ (kp ≫ k) ◁ (𝟙 (s1o ≫ bb ≫ w1 ≫ w2) ⊗≫ bUU.hom ▷ (w1 ≫ w2) ⊗≫ (bD) ◁ (aNG.hom ▷ (w2)) ⊗≫ (bD ≫ wD) ◁ G3.hom ⊗≫ 𝟙 (bD ≫ wD ≫ q3 ≫ x2) : s1o ≫ bb ≫ w1 ≫ w2 ⟶ bD ≫ wD ≫ q3 ≫ x2)) ▷ (w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [whisker_exchange eC.inv (𝟙 (s1o ≫ bb ≫ w1 ≫ w2) ⊗≫ bUU.hom ▷ (w1 ≫ w2) ⊗≫ (bD) ◁ (aNG.hom ▷ (w2)) ⊗≫ (bD ≫ wD) ◁ G3.hom ⊗≫ 𝟙 (bD ≫ wD ≫ q3 ≫ x2) : s1o ≫ bb ≫ w1 ≫ w2 ⟶ bD ≫ wD ≫ q3 ≫ x2)]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (((k ≫ bD) ◁ (𝟙 (gYo ≫ w1 ≫ w2) ⊗≫ aNG.hom ▷ (w2) ⊗≫ (wD) ◁ G3.hom ⊗≫ 𝟙 (wD ≫ q3 ≫ x2) : gYo ≫ w1 ≫ w2 ⟶ wD ≫ q3 ≫ x2) ≫ bnA.hom ▷ (wD ≫ q3 ≫ x2)) ▷ (w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ ((bnA.hom ▷ (gYo ≫ w1 ≫ w2) ≫ (bW ≫ q1) ◁ (𝟙 (gYo ≫ w1 ≫ w2) ⊗≫ aNG.hom ▷ (w2) ⊗≫ (wD) ◁ G3.hom ⊗≫ 𝟙 (wD ≫ q3 ≫ x2) : gYo ≫ w1 ≫ w2 ⟶ wD ≫ q3 ≫ x2)) ▷ (w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [whisker_exchange bnA.hom (𝟙 (gYo ≫ w1 ≫ w2) ⊗≫ aNG.hom ▷ (w2) ⊗≫ (wD) ◁ G3.hom ⊗≫ 𝟙 (wD ≫ q3 ≫ x2) : gYo ≫ w1 ≫ w2 ⟶ wD ≫ q3 ≫ x2)]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (gYo ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (((A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ≫ bW ≫ q1) ◁ (𝟙 (gYo ≫ w1 ≫ w2) ⊗≫ aNG.hom ▷ (w2) ⊗≫ (wD) ◁ G3.hom ⊗≫ 𝟙 (wD ≫ q3 ≫ x2) : gYo ≫ w1 ≫ w2 ⟶ wD ≫ q3 ≫ x2) ≫ (Fr.hom ▷ (bW ≫ q1)) ▷ (wD ≫ q3 ≫ x2)) ▷ (w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (gYo ≫ w1 ≫ w2 ≫ w3)) ⊗≫ ((Fr.hom ▷ (bW ≫ q1)) ▷ (gYo ≫ w1 ≫ w2) ≫ ((c1 ≫ c2 ≫ c3) ≫ bW ≫ q1) ◁ (𝟙 (gYo ≫ w1 ≫ w2) ⊗≫ aNG.hom ▷ (w2) ⊗≫ (wD) ◁ G3.hom ⊗≫ 𝟙 (wD ≫ q3 ≫ x2) : gYo ≫ w1 ≫ w2 ⟶ wD ≫ q3 ≫ x2)) ▷ (w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by rw [whisker_exchange (Fr.hom ▷ (bW ≫ q1)) (𝟙 (gYo ≫ w1 ≫ w2) ⊗≫ aNG.hom ▷ (w2) ⊗≫ (wD) ◁ G3.hom ⊗≫ 𝟙 (wD ≫ q3 ≫ x2) : gYo ≫ w1 ≫ w2 ⟶ wD ≫ q3 ≫ x2)]
    _ = 𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1o ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≫ k) ◁ (bUU.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp) ◁ (bnA.hom ▷ (gYo ≫ w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ gYo ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
