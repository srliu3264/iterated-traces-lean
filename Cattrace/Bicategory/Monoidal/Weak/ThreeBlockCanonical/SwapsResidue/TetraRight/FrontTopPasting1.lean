import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region F2: the pasting chain of the upper front, segment 1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/FrontTopPasting1`: G2 hand t1 for the paste owner G2 hand t2, 2026-12-02.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute
by the naturality of the monoidal symmetry map"). The statements are the agent's.

Segment 1 of six of the pasting chain of region F2 (`tetraRight_front_top`, `TetraRight/FrontSides`), in a bare bicategory `C` (free
letters, free isomorphisms between words, the facts used as hypotheses): the left side of F2 is brought to the normal form at the
upper tail cell through five intermediate paths; the six segments compose in `TetraRight/FrontTopHom`. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_front_top.py`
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

/-- **Pasting, the upper front of T2, segment 1** (bare bicategory; generated calc chain, `gen/gen_front_top.py` of G2 hand t1). Letters as in the module docstring. Moves: `rPre⁻¹` is exchanged behind the twelve cells up to `rPre` and the two cancel. -/
theorem tetraRightFrontTop_pasting_pre {q0 q1 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p18 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 p19 p20 p17 p16 p15 p12 p14 : C}
    {s1 : q0 ⟶ q1}
    {s2 : q1 ⟶ p0}
    {b0 : p0 ⟶ p1}
    {t1 : p1 ⟶ p2}
    {t2 : p2 ⟶ p3}
    {t3 : p3 ⟶ p4}
    {t4 : p4 ⟶ p5}
    {c1 : p5 ⟶ p6}
    {c2 : p6 ⟶ p7}
    {c3 : p7 ⟶ p8}
    {c4 : p8 ⟶ p9}
    {x1 : p5 ⟶ p18}
    {x2 : p18 ⟶ p9}
    {x3 : p9 ⟶ p8}
    {f1 : q0 ⟶ a1}
    {f2 : a1 ⟶ a2}
    {f3 : a2 ⟶ a3}
    {gm : a3 ⟶ a4}
    {g1 : a4 ⟶ a5}
    {g2 : a5 ⟶ a6}
    {g3 : a6 ⟶ a7}
    {g4 : a7 ⟶ p18}
    {e3 : p18 ⟶ p5}
    {xp : a7 ⟶ a8}
    {gq : a8 ⟶ p9}
    {h1 : a4 ⟶ a9}
    {h2 : a9 ⟶ a7}
    {j1 : a3 ⟶ a10}
    {gm' : a10 ⟶ a9}
    {n12 : a8 ⟶ p9}
    {n1 : a8 ⟶ a11}
    {n2 : a11 ⟶ p9}
    {d1 : p8 ⟶ p19}
    {d2 : p19 ⟶ p20}
    {d2' : p20 ⟶ p19}
    {d1' : p19 ⟶ p8}
    {l3 : a7 ⟶ p17}
    {xq : p17 ⟶ a11}
    {l2 : a9 ⟶ p16}
    {e1 : p16 ⟶ p17}
    {l1 : a10 ⟶ p15}
    {b3 : p15 ⟶ p16}
    {v1 : p0 ⟶ a3}
    {w1 : p1 ⟶ a4}
    {VV : p0 ⟶ p15}
    {VV' : p0 ⟶ p15}
    {k1 : p0 ⟶ p12}
    {k2 : p12 ⟶ p14}
    {k3 : p14 ⟶ p15}
    {e2 : p17 ⟶ p18}
    (Xi : c1 ≫ c2 ≫ c3 ≅ x1 ≫ x2 ≫ x3)
    (ec : x3 ≫ c4 ≅ 𝟙 p9)
    (PAB : w1 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≅ t1 ≫ t2 ≫ t3 ≫ t4)
    (bnRho : v1 ≫ gm ≅ b0 ≫ w1)
    (rPre : f1 ≫ f2 ≫ f3 ≅ s1 ≫ s2 ≫ v1)
    (hy : 𝟙 p18 ≅ e3 ≫ x1)
    (bnR : g4 ≫ x2 ≅ xp ≫ gq)
    (R0x : h1 ≫ h2 ≅ g1 ≫ g2 ≫ g3)
    (bnJ : j1 ≫ gm' ≅ gm ≫ h1)
    (tLIs : n12 ≅ gq)
    (tLC : n1 ≫ n2 ≅ n12)
    (ed : d1 ≫ d1' ≅ 𝟙 p8)
    (hd : 𝟙 p19 ≅ d2 ≫ d2')
    (bnN : l3 ≫ xq ≅ xp ≫ n1)
    (aNa : l2 ≫ e1 ≅ h2 ≫ l3)
    (bnL : l1 ≫ b3 ≅ gm' ≫ l2)
    (tRCf : v1 ≫ j1 ≫ l1 ≅ VV)
    (tRI5 : VV ≅ VV')
    (tRCg : k1 ≫ k2 ≫ k3 ≅ VV')
    (bnQ : e2 ≫ x2 ≅ xq ≫ n2) :
    (𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ rPre.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (f1 ≫ f2 ≫ f3 ≫ gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ (f1 ≫ f2 ≫ f3) ◁ (bnJ.inv ▷ (h2 ≫ xp ≫ gq)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ rPre.hom ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) : s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4 ⟶ s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) =
      𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1) ◁ (bnJ.inv ▷ (h2 ≫ xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) := by
  calc 𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ rPre.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (f1 ≫ f2 ≫ f3 ≫ gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ (f1 ≫ f2 ≫ f3) ◁ (bnJ.inv ▷ (h2 ≫ xp ≫ gq)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (f1 ≫ f2 ≫ f3 ≫ j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ rPre.hom ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)
      = 𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ (rPre.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2) ≫ (f1 ≫ f2 ≫ f3) ◁ (𝟙 (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2) ⊗≫ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ bnJ.inv ▷ (h2 ≫ xp ≫ gq) ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) : gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2 ⟶ j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ rPre.hom ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) := by bicategory
    _ = 𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ ((s1 ≫ s2 ≫ v1) ◁ (𝟙 (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2) ⊗≫ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ bnJ.inv ▷ (h2 ≫ xp ≫ gq) ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) : gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2 ⟶ j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ≫ rPre.inv ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ rPre.hom ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) := by rw [← whisker_exchange rPre.inv (𝟙 (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2) ⊗≫ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ bnJ.inv ▷ (h2 ≫ xp ≫ gq) ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) : gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2 ⟶ j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)]
    _ = 𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1) ◁ (bnJ.inv ▷ (h2 ≫ xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (rPre.inv ≫ rPre.hom) ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) := by bicategory
    _ = 𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1) ◁ (bnJ.inv ▷ (h2 ≫ xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (𝟙 (s1 ≫ s2 ≫ v1)) ▷ (j1 ≫ l1 ≫ b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ≫ c4) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4) ◁ (Xi.hom ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ x1 ≫ x2) ◁ ec.hom ⊗≫ (s1 ≫ s2 ≫ b0) ◁ (PAB.inv ▷ (x1 ≫ x2)) ⊗≫ (s1 ≫ s2) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ e3 ≫ x1 ≫ x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4) ◁ (hy.inv ▷ (x2)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm ≫ g1 ≫ g2 ≫ g3) ◁ bnR.hom ⊗≫ (s1 ≫ s2 ≫ v1 ≫ gm) ◁ (R0x.inv ▷ (xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1) ◁ (bnJ.inv ▷ (h2 ≫ xp ≫ gq)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLIs.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp) ◁ tLC.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2) ◁ ec.inv ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3) ◁ (ed.inv ▷ (c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2 ≫ xp ≫ n1 ≫ n2 ≫ x3 ≫ d1) ◁ (hd.hom ▷ (d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm' ≫ h2) ◁ (bnN.inv ▷ (n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1 ≫ gm') ◁ (aNa.inv ▷ (xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ v1 ≫ j1) ◁ (bnL.inv ▷ (e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCf.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRI5.hom ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2) ◁ (tRCg.inv ▷ (b3 ≫ e1 ≫ xq ≫ n2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1) ◁ (bnQ.inv ▷ (x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2) ◁ (hy.hom ▷ (x2 ≫ x3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3) ◁ (Xi.inv ▷ (d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4)) ⊗≫ 𝟙 (s1 ≫ s2 ≫ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1' ≫ c4) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
