import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region B3b (the intermediate chain of the lower back is the normal form): a tool of the pasting chain (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region T2-B3b`, part `TetraRight/BackSidesMid/NormalPastingTools`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"). The statements
are the agent's.

One lemma in a bare bicategory `C` (free letters, free isomorphisms between words, the facts used as hypotheses): the `Ξ` transport
of region B3b (`tetraRightBackBotMid_eq_normal`, `TetraRight/BackSidesMid`) in the form in which the pasting chain uses it. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_b3b.py`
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

/-- **The `Ξ` transport with `Ξ` on the other side** (bare bicategory). Letters: `Xi`, `Xi2` the cell `Ξ` at the target and at the source of a 1-cell `g` in its first slot, `srcNat` the pseudonaturality cell of its source word, `aNg`, `bUU`, `aNG` the three cells of the pseudonaturality cell of its target word. `hX0`: the modification axiom of `Ξ`. Then `Ξ⁻¹`, the cell of the source word and `Ξ` are the three cells of the target word. -/
theorem tetraRightBackBotMidNormal_xi_transport_inv {o2 o3 o4 o9 o10 o11 o12 o13 o14 o15 o16 o17 : C}
    {bb : o2 ⟶ o3}
    {w1 : o3 ⟶ o4}
    {t3 : o9 ⟶ o10}
    {aI : o10 ⟶ o2}
    {m1 : o10 ⟶ o11}
    {m2 : o11 ⟶ o12}
    {m3 : o12 ⟶ o4}
    {m1p : o9 ⟶ o13}
    {m2p : o13 ⟶ o14}
    {m3p : o14 ⟶ o15}
    {v : o15 ⟶ o4}
    {aI0 : o9 ⟶ o16}
    {bD : o16 ⟶ o17}
    {wD : o17 ⟶ o15}
    {s1o : o16 ⟶ o2}
    {gYo : o17 ⟶ o3}
    (Xi : m1 ≫ m2 ≫ m3 ≅ aI ≫ bb ≫ w1)
    (srcNat : t3 ≫ m1 ≫ m2 ≫ m3 ≅ m1p ≫ m2p ≫ m3p ≫ v)
    (Xi2 : m1p ≫ m2p ≫ m3p ≅ aI0 ≫ bD ≫ wD)
    (aNg : t3 ≫ aI ≅ aI0 ≫ s1o)
    (bUU : s1o ≫ bb ≅ bD ≫ gYo)
    (aNG : gYo ≫ w1 ≅ wD ≫ v)
    (hX0 : (𝟙 (t3 ≫ m1 ≫ m2 ≫ m3) ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) : t3 ≫ m1 ≫ m2 ≫ m3 ⟶ aI0 ≫ bD ≫ wD ≫ v) = 𝟙 (t3 ≫ m1 ≫ m2 ≫ m3) ⊗≫ srcNat.hom ⊗≫ Xi2.hom ▷ (v) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v)) :
    (𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ srcNat.hom ⊗≫ Xi2.hom ▷ (v) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) : t3 ≫ aI ≫ bb ≫ w1 ⟶ aI0 ≫ bD ≫ wD ≫ v) =
      𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by
  have hLeft : (𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) : t3 ≫ aI ≫ bb ≫ w1 ⟶ aI0 ≫ bD ≫ wD ≫ v) =
      𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ srcNat.hom ⊗≫ Xi2.hom ▷ (v) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by
    calc 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v)
        = 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ (𝟙 (t3 ≫ m1 ≫ m2 ≫ m3) ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v)) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by bicategory
      _ = 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ (𝟙 (t3 ≫ m1 ≫ m2 ≫ m3) ⊗≫ srcNat.hom ⊗≫ Xi2.hom ▷ (v) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v)) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by rw [hX0]
      _ = 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ srcNat.hom ⊗≫ Xi2.hom ▷ (v) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by bicategory
  have hRight : (𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) : t3 ≫ aI ≫ bb ≫ w1 ⟶ aI0 ≫ bD ≫ wD ≫ v) =
      𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by
    calc 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ Xi.inv ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v)
        = 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ (Xi.inv ≫ Xi.hom) ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by bicategory
      _ = 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ (t3) ◁ (𝟙 (aI ≫ bb ≫ w1)) ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (t3 ≫ aI ≫ bb ≫ w1) ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) := by bicategory
  exact hLeft.symm.trans hRight

end Pasting

end BraidedMonoidalBicategory

end Cattrace
