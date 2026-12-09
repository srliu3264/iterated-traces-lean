import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region F2: two passages of a word across a braiding (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/FrontTopPastingBraid`: G2 hand t1 for the paste owner G2 hand t2, 2026-12-02.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute
by the naturality of the monoidal symmetry map"). The statements are the agent's.

Two lemmas in a bare bicategory `C` (free letters, free isomorphisms between words, the facts used as hypotheses): the two places of
region F2 (`tetraRight_front_top`, `TetraRight/FrontSides`) where a word given up to a 2-cell passes a braiding — the second braiding
`b_{·,Ex}` (`tetraRightFrontTop_second_braiding`) and the full turn `b_{·,Y'}` (`tetraRightFrontTop_full_turn`). The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_front_top.py`
with `gen/pathgen.py` (every move: `bicategory` to a focused form of the composite, then one `rw`).

Letters (in `TetraRight/FrontSides` they are instantiated at the six strands; `Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`, `Ez = Z' ⊗ Z`, `By = Y ⊗ Z'`,
`W = By ⊗ Z`, `U = (Z ⊗ X') ⊗ X`, `ψ : Z' ⊗ U ⟶ Ez ⊗ Ex`, `rebr : Y' ⊗ W ⟶ Ey ⊗ Ez`, `ρ : By ⊗ U ⟶ (W ⊗ X') ⊗ X` the rebracketings):
`s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4` the source word of T2 (`b0 = b_{By⊗U,Y'}`, `t1 … t4` the tail of the shift, `c1 ≫ c2 ≫ c3`
the swap word, `c4 = a_{Ex,Ey,Ez}`); `x1 ≫ x2 ≫ x3` the target of `Ξ_{Ex,Ey,Ez}` (`x2 = b_{Ey⊗Ez,Ex}`); `f1 ≫ f2 ≫ f3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3`
the first-block form of the shift (`gm = b_{(W⊗X')⊗X,Y'}`, `g4 = rebr ⊗ U_{Ex}`, `e3 = a_{Ey,Ez,Ex}`); `v1 = ρ ⊗ U_{Y'}`, `w1 = U_{Y'} ⊗ ρ`;
`xp = b_{Y'⊗W,Ex}`, `gq = U_{Ex} ⊗ rebr`; `h1 ≫ h2` and `j1`, `gm' = b_{W⊗Ex,Y'}` the words of R0, R1 of `Θ_R(X, X', W, Y')`;
`n1 = U_{Ex} ⊗ (U_{Y'} ⊗ a_{Y,Z',Z})`, `n2 = U_{Ex} ⊗ a•_{Y',Y,Ez}`, `n12` their merge; `l1`, `l2`, `l3` the three whiskerings of `a_{Y,Z',Z}`;
`xq = b_{Y'⊗(Y⊗Ez),Ex}`, `b3 = b_{(Y⊗Ez)⊗Ex,Y'}`; `e1 ≫ e2 ≫ e3` the associators behind the full turn in the frame; `k1 ≫ k2 ≫ k3` the letters of
`κ ⊗ U_{Y'}` and `r1 ≫ q2 ≫ u3` those of `U_{Y'} ⊗ κ`, `b1`, `b2` the braidings between them; `VV`, `VV'`, `TT`, `TT'`, `GG` merged words;
`d1 ≫ d2 ≫ d2' ≫ d1'` the two zigzags of `a` that open the right frame.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **A two-letter word given up to a 2-cell passes a braiding** (bare bicategory; generated calc chain, `gen/gen_front_top.py` of G2 hand t1). Letters: `g4 = w ⊗ U_D` in front of a braiding `x2` and `gq = U_D ⊗ w` behind it, for a 1-cell `w` with a 2-cell to a two-letter word `P ≫ Q` (in T2: `w = rebr`, the cell `pentagonCell Y' Y Z' Z`, `D = Ex`); `tRIpC`, `tLIs⁻¹` that 2-cell under `− ⊗ U_D` and `U_D ⊗ −`, `tRC`, `tLC` the tensorators, `bnR`, `bnN`, `bnQ`, `bPQ` the pseudonaturality cells of `b` at `w`, `P`, `Q`, `P ≫ Q`. `hNat`: the 2-naturality of `b` at the 2-cell; `hCmp`: the composition axiom of `b` at `P ≫ Q`. Then the cell of `b` at `w`, followed by the 2-cell and the inverse cells at `P` and `Q`, is the 2-cell in front of the braiding. Moves: `hNat`, `hCmp`, three cancellations. -/
theorem tetraRightFrontTop_second_braiding {p18 p9 a7 a8 a11 p17 : C}
    {x2 : p18 ⟶ p9}
    {g4 : a7 ⟶ p18}
    {xp : a7 ⟶ a8}
    {gq : a8 ⟶ p9}
    {n12 : a8 ⟶ p9}
    {n1 : a8 ⟶ a11}
    {n2 : a11 ⟶ p9}
    {l3 : a7 ⟶ p17}
    {xq : p17 ⟶ a11}
    {e2 : p17 ⟶ p18}
    {GG : a7 ⟶ p18}
    (bnR : g4 ≫ x2 ≅ xp ≫ gq)
    (tLIs : n12 ≅ gq)
    (tLC : n1 ≫ n2 ≅ n12)
    (bnN : l3 ≫ xq ≅ xp ≫ n1)
    (bnQ : e2 ≫ x2 ≅ xq ≫ n2)
    (tRIpC : g4 ≅ GG)
    (tRC : l3 ≫ e2 ≅ GG)
    (bPQ : GG ≫ x2 ≅ xp ≫ n12)
    (hNat : (𝟙 (g4 ≫ x2) ⊗≫ bnR.hom ⊗≫ (xp) ◁ tLIs.inv ⊗≫ 𝟙 (xp ≫ n12) : g4 ≫ x2 ⟶ xp ≫ n12) = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ bPQ.hom ⊗≫ 𝟙 (xp ≫ n12))
    (hCmp : (𝟙 (GG ≫ x2) ⊗≫ bPQ.hom ⊗≫ 𝟙 (xp ≫ n12) : GG ≫ x2 ⟶ xp ≫ n12) = 𝟙 (GG ≫ x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ bnQ.hom ⊗≫ bnN.hom ▷ (n2) ⊗≫ (xp) ◁ tLC.hom ⊗≫ 𝟙 (xp ≫ n12)) :
    (𝟙 (g4 ≫ x2) ⊗≫ bnR.hom ⊗≫ (xp) ◁ tLIs.inv ⊗≫ (xp) ◁ tLC.inv ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) : g4 ≫ x2 ⟶ l3 ≫ e2 ≫ x2) =
      𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by
  calc 𝟙 (g4 ≫ x2) ⊗≫ bnR.hom ⊗≫ (xp) ◁ tLIs.inv ⊗≫ (xp) ◁ tLC.inv ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2)
      = 𝟙 (g4 ≫ x2) ⊗≫ (𝟙 (g4 ≫ x2) ⊗≫ bnR.hom ⊗≫ (xp) ◁ tLIs.inv ⊗≫ 𝟙 (xp ≫ n12)) ⊗≫ (xp) ◁ tLC.inv ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by bicategory
    _ = 𝟙 (g4 ≫ x2) ⊗≫ (𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ bPQ.hom ⊗≫ 𝟙 (xp ≫ n12)) ⊗≫ (xp) ◁ tLC.inv ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by rw [hNat]
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ (𝟙 (GG ≫ x2) ⊗≫ bPQ.hom ⊗≫ 𝟙 (xp ≫ n12)) ⊗≫ (xp) ◁ tLC.inv ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by bicategory
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ (𝟙 (GG ≫ x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ bnQ.hom ⊗≫ bnN.hom ▷ (n2) ⊗≫ (xp) ◁ tLC.hom ⊗≫ 𝟙 (xp ≫ n12)) ⊗≫ (xp) ◁ tLC.inv ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by rw [hCmp]
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ bnQ.hom ⊗≫ bnN.hom ▷ (n2) ⊗≫ (xp) ◁ (tLC.hom ≫ tLC.inv) ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by bicategory
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ bnQ.hom ⊗≫ bnN.hom ▷ (n2) ⊗≫ (xp) ◁ (𝟙 (n1 ≫ n2)) ⊗≫ bnN.inv ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ bnQ.hom ⊗≫ (bnN.hom ≫ bnN.inv) ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by bicategory
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ bnQ.hom ⊗≫ (𝟙 (l3 ≫ xq)) ▷ (n2) ⊗≫ (l3) ◁ bnQ.inv ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ (bnQ.hom ≫ bnQ.inv) ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by bicategory
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ (l3) ◁ (𝟙 (e2 ≫ x2)) ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (g4 ≫ x2) ⊗≫ tRIpC.hom ▷ (x2) ⊗≫ tRC.inv ▷ (x2) ⊗≫ 𝟙 (l3 ≫ e2 ≫ x2) := by bicategory

/-- **Two three-letter words with a 2-cell between them pass a braiding** (bare bicategory). Letters: `v1 ≫ j1 ≫ l1` and `k1 ≫ k2 ≫ k3` two words under `− ⊗ U_D` in front of the braidings, `w1 ≫ h1 ≫ l2` and `r1 ≫ q2 ≫ u3` the same words under `U_D ⊗ −` behind them; `bnRho`, `bnJ`, `bnL` and `bnA`, `bnK`, `bnI` the pseudonaturality cells of `b` at the letters; `tRCf`, `tRCg`, `tLCf`, `tLCg` the tensorators; `tRI5`, `tLI5` a 2-cell between the two words under `− ⊗ U_D` and `U_D ⊗ −` (in T2: the five-strand cell, `D = Y'`). `hE`: the two passes agree — both are the cell of `b` at the first word (the composition axiom of `b` at each word and its 2-naturality at the 2-cell). Then carrying the first word in front of the braiding letter by letter and applying the 2-cell there is applying the 2-cell behind the braiding and carrying the second word in front. Moves: both sides are the path `bnRho⁻¹, bnJ⁻¹, bnL⁻¹, tRCf, tRCf⁻¹, bnL, bnJ, bnRho, tLCf, tLI5, tLCg⁻¹, bnA⁻¹, bnK⁻¹, bnI⁻¹` — by four cancellations, resp. by `hE` and five cancellations. -/
theorem tetraRightFrontTop_full_turn {p0 p1 a3 a4 a9 a10 p16 p15 p12 p14 p11 p13 : C}
    {b0 : p0 ⟶ p1}
    {gm : a3 ⟶ a4}
    {h1 : a4 ⟶ a9}
    {j1 : a3 ⟶ a10}
    {gm' : a10 ⟶ a9}
    {l2 : a9 ⟶ p16}
    {l1 : a10 ⟶ p15}
    {b3 : p15 ⟶ p16}
    {v1 : p0 ⟶ a3}
    {w1 : p1 ⟶ a4}
    {VV : p0 ⟶ p15}
    {VV' : p0 ⟶ p15}
    {k1 : p0 ⟶ p12}
    {k2 : p12 ⟶ p14}
    {k3 : p14 ⟶ p15}
    {TT : p1 ⟶ p16}
    {TT' : p1 ⟶ p16}
    {r1 : p1 ⟶ p11}
    {q2 : p11 ⟶ p13}
    {u3 : p13 ⟶ p16}
    {b1 : p12 ⟶ p11}
    {b2 : p14 ⟶ p13}
    (bnRho : v1 ≫ gm ≅ b0 ≫ w1)
    (bnJ : j1 ≫ gm' ≅ gm ≫ h1)
    (bnL : l1 ≫ b3 ≅ gm' ≫ l2)
    (tRCf : v1 ≫ j1 ≫ l1 ≅ VV)
    (tRI5 : VV ≅ VV')
    (tRCg : k1 ≫ k2 ≫ k3 ≅ VV')
    (tLCf : w1 ≫ h1 ≫ l2 ≅ TT)
    (tLI5 : TT ≅ TT')
    (tLCg : r1 ≫ q2 ≫ u3 ≅ TT')
    (bnA : k1 ≫ b1 ≅ b0 ≫ r1)
    (bnK : k2 ≫ b2 ≅ b1 ≫ q2)
    (bnI : k3 ≫ b3 ≅ b2 ≫ u3)
    (hE : (𝟙 (VV ≫ b3) ⊗≫ tRCf.inv ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ 𝟙 (b0 ≫ TT) : VV ≫ b3 ⟶ b0 ≫ TT) = 𝟙 (VV ≫ b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ bnA.hom ▷ (q2 ≫ u3) ⊗≫ (b0) ◁ tLCg.hom ⊗≫ (b0) ◁ tLI5.inv ⊗≫ 𝟙 (b0 ≫ TT)) :
    (𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) : b0 ≫ w1 ≫ h1 ≫ l2 ⟶ k1 ≫ k2 ≫ k3 ≫ b3) =
      𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by
  have hRight : (𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRCf.inv ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) : b0 ≫ w1 ≫ h1 ≫ l2 ⟶ k1 ≫ k2 ≫ k3 ≫ b3) =
      𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by
    calc 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRCf.inv ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3)
        = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ (tRCf.hom ≫ tRCf.inv) ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ (𝟙 (v1 ≫ j1 ≫ l1)) ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ (bnL.inv ≫ bnL.hom) ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ (𝟙 (gm' ≫ l2)) ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ ((bnJ.inv ≫ bnJ.hom) ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ ((𝟙 (gm ≫ h1)) ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ (bnRho.inv ≫ bnRho.hom) ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ (𝟙 (b0 ≫ w1)) ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
  have hLeft : (𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRCf.inv ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) : b0 ≫ w1 ≫ h1 ≫ l2 ⟶ k1 ≫ k2 ≫ k3 ≫ b3) =
      𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by
    calc 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRCf.inv ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3)
        = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ (𝟙 (VV ≫ b3) ⊗≫ tRCf.inv ▷ (b3) ⊗≫ (v1 ≫ j1) ◁ bnL.hom ⊗≫ (v1) ◁ (bnJ.hom ▷ (l2)) ⊗≫ bnRho.hom ▷ (h1 ≫ l2) ⊗≫ (b0) ◁ tLCf.hom ⊗≫ 𝟙 (b0 ≫ TT)) ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ (𝟙 (VV ≫ b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ bnA.hom ▷ (q2 ≫ u3) ⊗≫ (b0) ◁ tLCg.hom ⊗≫ (b0) ◁ tLI5.inv ⊗≫ 𝟙 (b0 ≫ TT)) ⊗≫ (b0) ◁ tLI5.hom ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [hE]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ bnA.hom ▷ (q2 ≫ u3) ⊗≫ (b0) ◁ tLCg.hom ⊗≫ (b0) ◁ (tLI5.inv ≫ tLI5.hom) ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ bnA.hom ▷ (q2 ≫ u3) ⊗≫ (b0) ◁ tLCg.hom ⊗≫ (b0) ◁ (𝟙 (TT')) ⊗≫ (b0) ◁ tLCg.inv ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ bnA.hom ▷ (q2 ≫ u3) ⊗≫ (b0) ◁ (tLCg.hom ≫ tLCg.inv) ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ bnA.hom ▷ (q2 ≫ u3) ⊗≫ (b0) ◁ (𝟙 (r1 ≫ q2 ≫ u3)) ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ (bnA.hom ≫ bnA.inv) ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ (bnK.hom ▷ (u3)) ⊗≫ (𝟙 (k1 ≫ b1)) ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ ((bnK.hom ≫ bnK.inv) ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ bnI.hom ⊗≫ (k1) ◁ ((𝟙 (k2 ≫ b2)) ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ (bnI.hom ≫ bnI.inv) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ (k1 ≫ k2) ◁ (𝟙 (k3 ≫ b3)) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b0 ≫ w1 ≫ h1 ≫ l2) ⊗≫ bnRho.inv ▷ (h1 ≫ l2) ⊗≫ (v1) ◁ (bnJ.inv ▷ (l2)) ⊗≫ (v1 ≫ j1) ◁ bnL.inv ⊗≫ tRCf.hom ▷ (b3) ⊗≫ tRI5.hom ▷ (b3) ⊗≫ tRCg.inv ▷ (b3) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) := by bicategory
  exact hLeft.symm.trans hRight

end Pasting

end BraidedMonoidalBicategory

end Cattrace
