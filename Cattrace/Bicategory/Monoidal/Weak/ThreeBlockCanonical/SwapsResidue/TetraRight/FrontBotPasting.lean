import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The right tetrahedron T2 of (Σ), region F1: the pasting lemmas of the lower front (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/FrontBotPasting`: G2 hand t1 for the paste owner G2 hand t2, 2026-12-02.
Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute
by the naturality of the monoidal symmetry map"). The statements are the agent's.

Three lemmas in a bare bicategory `C`: the 1-cells are free letters, the 2-cells free isomorphisms between words, the facts used are
hypotheses. `counitSquare_insert_of_paste` is the mate step of region F1 (`tetraRight_front_bot`, `TetraRight/FrontSides`) in the form in
which it is used; `tetraRightFrontBot_pasting_side` and `tetraRightFrontBot_pasting_normal` bring the two sides of F1 to one common
path. In `TetraRight/FrontSides` the letters are instantiated at the six strands (`Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`, `Ez = Z' ⊗ Z`,
`U = (Z ⊗ X') ⊗ X`, `ψ : Z' ⊗ U ⟶ Ez ⊗ Ex` the rebracketing): `b0 = b_{By⊗U,Y'}`, `t1 ≫ t2 ≫ t3 ≫ t4` the tail of the shift (`t4 = U_{Ey} ⊗ ψ`),
`c1 ≫ c2 ≫ c3` the swap word, `c1' = b_{Ey,Z'⊗U}`, `m1 = ψ ⊗ U_{Ey}`, `m1' = ψ ⊗ (U_{Y'} ⊗ U_Y)`, `r1 = U_{Y'} ⊗ a_{Y,Z',U}`, `r2 = a•_{Y',Y,Z'⊗U}`,
`k1 = a_{Y,Z',U} ⊗ U_{Y'}`, `b1 = b_{Y⊗(Z'⊗U),Y'}`, `q1 = (U_{Y'} ⊗ U_Y) ⊗ ψ`, `q2 = U_{Y'} ⊗ (U_Y ⊗ ψ)`, `r2' = a•_{Y',Y,Ez⊗Ex}`, `k2 = (U_Y ⊗ ψ) ⊗ U_{Y'}`,
`b2 = b_{Y⊗(Ez⊗Ex),Y'}`, `k3 = a•_{Y,Ez,Ex} ⊗ U_{Y'}`, `k3' = a_{Y,Ez,Ex} ⊗ U_{Y'}`, `b3 = b_{(Y⊗Ez)⊗Ex,Y'}`, `w3 = U_{Y'} ⊗ a_{Y,Ez,Ex}`,
`u3 = U_{Y'} ⊗ a•_{Y,Ez,Ex}`, `e1 ≫ e2 ≫ e3` the source of `pentagonCell Y' Y Ez Ex`, `d1 ≫ d2 ≫ d2' ≫ d1'` the two zigzags of `a` that open
the right frame. The proofs are `calc` chains of `whisker_exchange` moves written by the generator
`lean/.sandbox/G2/tetra_left_t1/gen/gen_front_bot.py` with `gen/pathgen.py` (every move: `bicategory` to a focused form of the composite,
then one `rw`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The mate step in insert form** (bare bicategory). Letters: `k3 ≫ k3'` and `u3 ≫ w3` two composites with counits `ek`, `eu` (in T2: `(a• ⊗ U) ⊙ (a ⊗ U)` in front of a braiding `b2` and `(U ⊗ a•) ⊙ (U ⊗ a)` behind it), `bnP : k3' ≫ b2 ≅ b3 ≫ w3` and `bnI : k3 ≫ b3 ≅ b2 ≫ u3` the cells carrying the two factors across (the pseudonaturality cells of `b` at an equivalence and at its inverse). `hPaste`: inserting `k3 ≫ k3'` in front, carrying both factors across and cancelling `u3 ≫ w3` behind is the identity (the pasted form of "the cell at the inverse is the mate of the cell at the equivalence": the composition and unit axioms of `b` and its naturality at the counit). Then inserting behind and carrying `u3` to the front is inserting in front and carrying `k3'` behind. Moves: both sides are the path `ek⁻¹, bnP, bnI, eu, eu⁻¹, bnI⁻¹` — by two cancellations, resp. by `hPaste`. -/
theorem counitSquare_insert_of_paste {p14 p13 p15 p16 : C}
    {b2 : p14 ⟶ p13}
    {k3 : p14 ⟶ p15}
    {k3' : p15 ⟶ p14}
    {b3 : p15 ⟶ p16}
    {w3 : p16 ⟶ p13}
    {u3 : p13 ⟶ p16}
    (bnI : k3 ≫ b3 ≅ b2 ≫ u3)
    (bnP : k3' ≫ b2 ≅ b3 ≫ w3)
    (ek : k3 ≫ k3' ≅ 𝟙 p14)
    (eu : u3 ≫ w3 ≅ 𝟙 p13)
    (hPaste : (𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ eu.hom ⊗≫ 𝟙 (b2) : b2 ⟶ b2) = 𝟙 (b2)) :
    (𝟙 (b2) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) : b2 ⟶ k3 ≫ b3 ≫ w3) =
      𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by
  have h1 : (𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ eu.hom ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) : b2 ⟶ k3 ≫ b3 ≫ w3) =
      𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by
    calc 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ eu.hom ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3)
        = 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ (eu.hom ≫ eu.inv) ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by bicategory
      _ = 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ (𝟙 (u3 ≫ w3)) ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ (bnI.hom ≫ bnI.inv) ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by bicategory
      _ = 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ (𝟙 (k3 ≫ b3)) ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by bicategory
  have h2 : (𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ eu.hom ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) : b2 ⟶ k3 ≫ b3 ≫ w3) =
      𝟙 (b2) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by
    calc 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ eu.hom ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3)
        = 𝟙 (b2) ⊗≫ (𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ bnI.hom ▷ (w3) ⊗≫ (b2) ◁ eu.hom ⊗≫ 𝟙 (b2)) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by bicategory
      _ = 𝟙 (b2) ⊗≫ (𝟙 (b2)) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by rw [hPaste]
      _ = 𝟙 (b2) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) := by bicategory
  exact h2.symm.trans h1

/-- **Pasting, the lower front of T2 (the side)** (bare bicategory; generated calc chain, `gen/gen_front_bot.py` of G2 hand t1). Letters: the word `b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3` is the full-turn braiding, the tail of the shift and the swap word; `bnPsi`, `bnE`, `bnA`, `bnK`, `bnP` pseudonaturality cells of `b`, `R0`, `pC` pentagon cells, `tIL`, `tIR` unit constraints of `⊗`, `aN` a pseudonaturality cell of `a•`, `ed`, `ek` counits, `hd` a unit. Moves: the two zigzag cells `ed⁻¹`, `hd` are exchanged to the end; `bnPsi` is exchanged behind `R0⁻¹`, `bnA⁻¹` and split by the unit axiom `hU` of `b`; `tIR`, `tIR⁻¹` and `bnE`, `bnE⁻¹` cancel; `bnA⁻¹` is exchanged behind `tIL⁻¹`, `aN⁻¹`. -/
theorem tetraRightFrontBot_pasting_side {p0 p1 p2 p3 p4 p5 p6 p7 p8 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : C}
    {b0 : p0 ⟶ p1}
    {t1 : p1 ⟶ p2}
    {t2 : p2 ⟶ p3}
    {t3 : p3 ⟶ p4}
    {t4 : p4 ⟶ p5}
    {c1 : p5 ⟶ p6}
    {c2 : p6 ⟶ p7}
    {c3 : p7 ⟶ p8}
    {c1' : p4 ⟶ p10}
    {m1 : p10 ⟶ p6}
    {m1' : p10 ⟶ p6}
    {r1 : p1 ⟶ p11}
    {r2 : p11 ⟶ p4}
    {k1 : p0 ⟶ p12}
    {b1 : p12 ⟶ p11}
    {q1 : p4 ⟶ p5}
    {q2 : p11 ⟶ p13}
    {r2' : p13 ⟶ p5}
    {k2 : p12 ⟶ p14}
    {b2 : p14 ⟶ p13}
    {k3 : p14 ⟶ p15}
    {k3' : p15 ⟶ p14}
    {b3 : p15 ⟶ p16}
    {w3 : p16 ⟶ p13}
    {e1 : p16 ⟶ p17}
    {e2 : p17 ⟶ p18}
    {e3 : p18 ⟶ p5}
    {d1 : p8 ⟶ p19}
    {d2 : p19 ⟶ p20}
    {d2' : p20 ⟶ p19}
    {d1' : p19 ⟶ p8}
    (bnPsi : t4 ≫ c1 ≅ c1' ≫ m1)
    (R0 : r1 ≫ r2 ≅ t1 ≫ t2 ≫ t3)
    (bnA : k1 ≫ b1 ≅ b0 ≫ r1)
    (tIR : m1' ≅ m1)
    (ed : d1 ≫ d1' ≅ 𝟙 p8)
    (hd : 𝟙 p19 ≅ d2 ≫ d2')
    (bnE : q1 ≫ c1 ≅ c1' ≫ m1')
    (aN : q2 ≫ r2' ≅ r2 ≫ q1)
    (bnK : k2 ≫ b2 ≅ b1 ≫ q2)
    (ek : k3 ≫ k3' ≅ 𝟙 p14)
    (bnP : k3' ≫ b2 ≅ b3 ≫ w3)
    (pC : e1 ≫ e2 ≫ e3 ≅ w3 ≫ r2')
    (tIL : q1 ≅ t4)
    (hU : (𝟙 (t4 ≫ c1) ⊗≫ bnPsi.hom ⊗≫ 𝟙 (c1' ≫ m1) : t4 ≫ c1 ⟶ c1' ≫ m1) = 𝟙 (t4 ≫ c1) ⊗≫ tIL.inv ▷ (c1) ⊗≫ bnE.hom ⊗≫ (c1') ◁ tIR.hom ⊗≫ 𝟙 (c1' ≫ m1)) :
    (𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0 ≫ t1 ≫ t2 ≫ t3) ◁ (bnPsi.hom ▷ (c2 ≫ c3)) ⊗≫ (b0) ◁ (R0.inv ▷ (c1' ≫ m1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ c1' ≫ m1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1' ≫ m1' ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1' ≫ m1' ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') : b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ⟶ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') =
      𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by
  calc 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0 ≫ t1 ≫ t2 ≫ t3) ◁ (bnPsi.hom ▷ (c2 ≫ c3)) ⊗≫ (b0) ◁ (R0.inv ▷ (c1' ≫ m1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ c1' ≫ m1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1' ≫ m1' ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1' ≫ m1' ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')
      = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0 ≫ t1 ≫ t2 ≫ t3) ◁ (bnPsi.hom ▷ (c2 ≫ c3)) ⊗≫ (b0) ◁ (R0.inv ▷ (c1' ≫ m1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ c1' ≫ m1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1' ≫ m1' ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1) ◁ ((((b1 ≫ r2 ≫ c1' ≫ m1') ≫ c2 ≫ c3 ≫ d1) ◁ hd.hom ≫ ((𝟙 (b1 ≫ r2 ≫ c1' ≫ m1') ⊗≫ (b1 ≫ r2) ◁ bnE.inv ⊗≫ (b1) ◁ (aN.inv ▷ (c1)) ⊗≫ bnK.inv ▷ (r2' ≫ c1) ⊗≫ (k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1)) ⊗≫ (k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1)) ⊗≫ (k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1)) ⊗≫ 𝟙 (k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) : b1 ≫ r2 ≫ c1' ≫ m1' ⟶ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ▷ (c2 ≫ c3 ≫ d1)) ▷ (d2 ≫ d2')) ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0 ≫ t1 ≫ t2 ≫ t3) ◁ (bnPsi.hom ▷ (c2 ≫ c3)) ⊗≫ (b0) ◁ (R0.inv ▷ (c1' ≫ m1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ c1' ≫ m1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1' ≫ m1' ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1) ◁ ((((𝟙 (b1 ≫ r2 ≫ c1' ≫ m1') ⊗≫ (b1 ≫ r2) ◁ bnE.inv ⊗≫ (b1) ◁ (aN.inv ▷ (c1)) ⊗≫ bnK.inv ▷ (r2' ≫ c1) ⊗≫ (k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1)) ⊗≫ (k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1)) ⊗≫ (k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1)) ⊗≫ 𝟙 (k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) : b1 ≫ r2 ≫ c1' ≫ m1' ⟶ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ▷ (c2 ≫ c3 ≫ d1)) ▷ (𝟙 p19) ≫ ((k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ≫ c2 ≫ c3 ≫ d1) ◁ hd.hom) ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [whisker_exchange ((𝟙 (b1 ≫ r2 ≫ c1' ≫ m1') ⊗≫ (b1 ≫ r2) ◁ bnE.inv ⊗≫ (b1) ◁ (aN.inv ▷ (c1)) ⊗≫ bnK.inv ▷ (r2' ≫ c1) ⊗≫ (k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1)) ⊗≫ (k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1)) ⊗≫ (k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1)) ⊗≫ 𝟙 (k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) : b1 ≫ r2 ≫ c1' ≫ m1' ⟶ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ▷ (c2 ≫ c3 ≫ d1)) hd.hom]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0 ≫ t1 ≫ t2 ≫ t3) ◁ (bnPsi.hom ▷ (c2 ≫ c3)) ⊗≫ (b0) ◁ (R0.inv ▷ (c1' ≫ m1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ c1' ≫ m1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1) ◁ (((b1 ≫ r2 ≫ c1' ≫ m1') ≫ c2 ≫ c3) ◁ ed.inv ≫ ((𝟙 (b1 ≫ r2 ≫ c1' ≫ m1') ⊗≫ (b1 ≫ r2) ◁ bnE.inv ⊗≫ (b1) ◁ (aN.inv ▷ (c1)) ⊗≫ bnK.inv ▷ (r2' ≫ c1) ⊗≫ (k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1)) ⊗≫ (k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1)) ⊗≫ (k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1)) ⊗≫ 𝟙 (k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) : b1 ≫ r2 ≫ c1' ≫ m1' ⟶ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ▷ (c2 ≫ c3)) ▷ (d1 ≫ d1')) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0 ≫ t1 ≫ t2 ≫ t3) ◁ (bnPsi.hom ▷ (c2 ≫ c3)) ⊗≫ (b0) ◁ (R0.inv ▷ (c1' ≫ m1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ c1' ≫ m1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1) ◁ (((𝟙 (b1 ≫ r2 ≫ c1' ≫ m1') ⊗≫ (b1 ≫ r2) ◁ bnE.inv ⊗≫ (b1) ◁ (aN.inv ▷ (c1)) ⊗≫ bnK.inv ▷ (r2' ≫ c1) ⊗≫ (k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1)) ⊗≫ (k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1)) ⊗≫ (k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1)) ⊗≫ 𝟙 (k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) : b1 ≫ r2 ≫ c1' ≫ m1' ⟶ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ▷ (c2 ≫ c3)) ▷ (𝟙 p8) ≫ ((k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ≫ c2 ≫ c3) ◁ ed.inv) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [whisker_exchange ((𝟙 (b1 ≫ r2 ≫ c1' ≫ m1') ⊗≫ (b1 ≫ r2) ◁ bnE.inv ⊗≫ (b1) ◁ (aN.inv ▷ (c1)) ⊗≫ bnK.inv ▷ (r2' ≫ c1) ⊗≫ (k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1)) ⊗≫ (k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1)) ⊗≫ (k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1)) ⊗≫ 𝟙 (k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) : b1 ≫ r2 ≫ c1' ≫ m1' ⟶ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1) ▷ (c2 ≫ c3)) ed.inv]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ ((b0 ≫ t1 ≫ t2 ≫ t3) ◁ bnPsi.hom ≫ (𝟙 (b0 ≫ t1 ≫ t2 ≫ t3) ⊗≫ (b0) ◁ R0.inv ⊗≫ bnA.inv ▷ (r2) ⊗≫ 𝟙 (k1 ≫ b1 ≫ r2) : b0 ≫ t1 ≫ t2 ≫ t3 ⟶ k1 ≫ b1 ≫ r2) ▷ (c1' ≫ m1)) ▷ (c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ ((𝟙 (b0 ≫ t1 ≫ t2 ≫ t3) ⊗≫ (b0) ◁ R0.inv ⊗≫ bnA.inv ▷ (r2) ⊗≫ 𝟙 (k1 ≫ b1 ≫ r2) : b0 ≫ t1 ≫ t2 ≫ t3 ⟶ k1 ≫ b1 ≫ r2) ▷ (t4 ≫ c1) ≫ (k1 ≫ b1 ≫ r2) ◁ bnPsi.hom) ▷ (c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [whisker_exchange (𝟙 (b0 ≫ t1 ≫ t2 ≫ t3) ⊗≫ (b0) ◁ R0.inv ⊗≫ bnA.inv ▷ (r2) ⊗≫ 𝟙 (k1 ≫ b1 ≫ r2) : b0 ≫ t1 ≫ t2 ≫ t3 ⟶ k1 ≫ b1 ≫ r2) bnPsi.hom]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ ((𝟙 (t4 ≫ c1) ⊗≫ bnPsi.hom ⊗≫ 𝟙 (c1' ≫ m1)) ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ ((𝟙 (t4 ≫ c1) ⊗≫ tIL.inv ▷ (c1) ⊗≫ bnE.hom ⊗≫ (c1') ◁ tIR.hom ⊗≫ 𝟙 (c1' ≫ m1)) ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ (tIR.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [hU]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.hom ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ ((tIR.hom ≫ tIR.inv) ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.hom ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2 ≫ c1') ◁ ((𝟙 (m1')) ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (bnE.inv ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [Iso.hom_inv_id]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ ((bnE.hom ≫ bnE.inv) ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (r2 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ b1 ≫ r2) ◁ ((𝟙 (q1 ≫ c1)) ▷ (c2 ≫ c3)) ⊗≫ (k1 ≫ b1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [Iso.hom_inv_id]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (bnA.inv ▷ (r2 ≫ t4) ≫ (k1 ≫ b1) ◁ (𝟙 (r2 ≫ t4) ⊗≫ (r2) ◁ tIL.inv ⊗≫ aN.inv ⊗≫ 𝟙 (q2 ≫ r2') : r2 ≫ t4 ⟶ q2 ≫ r2')) ▷ (c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ ((b0 ≫ r1) ◁ (𝟙 (r2 ≫ t4) ⊗≫ (r2) ◁ tIL.inv ⊗≫ aN.inv ⊗≫ 𝟙 (q2 ≫ r2') : r2 ≫ t4 ⟶ q2 ≫ r2') ≫ bnA.inv ▷ (q2 ≫ r2')) ▷ (c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [← whisker_exchange bnA.inv (𝟙 (r2 ≫ t4) ⊗≫ (r2) ◁ tIL.inv ⊗≫ aN.inv ⊗≫ 𝟙 (q2 ≫ r2') : r2 ≫ t4 ⟶ q2 ≫ r2')]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory

/-- **Pasting, the lower front of T2 (the normal form)** (bare bicategory; generated calc chain). Letters as in `tetraRightFrontBot_pasting_side`; `eu` the counit behind the braiding, `bnI` the pseudonaturality cell of `b` at the inverse equivalence. Moves: `pC⁻¹` is exchanged behind the three cells of `b`; `eu⁻¹` behind `bnA⁻¹`, `bnK⁻¹`; then `eu⁻¹`, `bnI⁻¹` are replaced by `ek⁻¹`, `bnP` (the mate step `hMate`). -/
theorem tetraRightFrontBot_pasting_normal {p0 p1 p2 p3 p4 p5 p6 p7 p8 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : C}
    {b0 : p0 ⟶ p1}
    {t1 : p1 ⟶ p2}
    {t2 : p2 ⟶ p3}
    {t3 : p3 ⟶ p4}
    {t4 : p4 ⟶ p5}
    {c1 : p5 ⟶ p6}
    {c2 : p6 ⟶ p7}
    {c3 : p7 ⟶ p8}
    {r1 : p1 ⟶ p11}
    {r2 : p11 ⟶ p4}
    {k1 : p0 ⟶ p12}
    {b1 : p12 ⟶ p11}
    {q1 : p4 ⟶ p5}
    {q2 : p11 ⟶ p13}
    {r2' : p13 ⟶ p5}
    {k2 : p12 ⟶ p14}
    {b2 : p14 ⟶ p13}
    {k3 : p14 ⟶ p15}
    {k3' : p15 ⟶ p14}
    {b3 : p15 ⟶ p16}
    {w3 : p16 ⟶ p13}
    {u3 : p13 ⟶ p16}
    {e1 : p16 ⟶ p17}
    {e2 : p17 ⟶ p18}
    {e3 : p18 ⟶ p5}
    {d1 : p8 ⟶ p19}
    {d2 : p19 ⟶ p20}
    {d2' : p20 ⟶ p19}
    {d1' : p19 ⟶ p8}
    (R0 : r1 ≫ r2 ≅ t1 ≫ t2 ≫ t3)
    (tIL : q1 ≅ t4)
    (aN : q2 ≫ r2' ≅ r2 ≫ q1)
    (eu : u3 ≫ w3 ≅ 𝟙 p13)
    (pC : e1 ≫ e2 ≫ e3 ≅ w3 ≫ r2')
    (bnA : k1 ≫ b1 ≅ b0 ≫ r1)
    (bnK : k2 ≫ b2 ≅ b1 ≫ q2)
    (bnI : k3 ≫ b3 ≅ b2 ≫ u3)
    (ed : d1 ≫ d1' ≅ 𝟙 p8)
    (hd : 𝟙 p19 ≅ d2 ≫ d2')
    (ek : k3 ≫ k3' ≅ 𝟙 p14)
    (bnP : k3' ≫ b2 ≅ b3 ≫ w3)
    (hMate : (𝟙 (b2) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3) : b2 ⟶ k3 ≫ b3 ≫ w3) = 𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3)) :
    (𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ q2) ◁ (eu.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ q2 ≫ u3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ u3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (bnI.inv ▷ (e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') : b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3 ⟶ k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') =
      𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by
  calc 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ q2) ◁ (eu.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ q2 ≫ u3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ u3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (bnI.inv ▷ (e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1')
      = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ q2) ◁ (eu.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ ((b0 ≫ r1 ≫ q2 ≫ u3) ◁ pC.inv ≫ (𝟙 (b0 ≫ r1 ≫ q2 ≫ u3) ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) : b0 ≫ r1 ≫ q2 ≫ u3 ⟶ k1 ≫ k2 ≫ k3 ≫ b3) ▷ (e1 ≫ e2 ≫ e3)) ▷ (c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ q2) ◁ (eu.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ ((𝟙 (b0 ≫ r1 ≫ q2 ≫ u3) ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) : b0 ≫ r1 ≫ q2 ≫ u3 ⟶ k1 ≫ k2 ≫ k3 ≫ b3) ▷ (w3 ≫ r2') ≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ pC.inv) ▷ (c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [whisker_exchange (𝟙 (b0 ≫ r1 ≫ q2 ≫ u3) ⊗≫ bnA.inv ▷ (q2 ≫ u3) ⊗≫ (k1) ◁ (bnK.inv ▷ (u3)) ⊗≫ (k1 ≫ k2) ◁ bnI.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3) : b0 ≫ r1 ≫ q2 ≫ u3 ⟶ k1 ≫ k2 ≫ k3 ≫ b3) pC.inv]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ ((b0 ≫ r1 ≫ q2) ◁ eu.inv ≫ (𝟙 (b0 ≫ r1 ≫ q2) ⊗≫ bnA.inv ▷ (q2) ⊗≫ (k1) ◁ bnK.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ b2) : b0 ≫ r1 ≫ q2 ⟶ k1 ≫ k2 ≫ b2) ▷ (u3 ≫ w3)) ▷ (r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ k2) ◁ (bnI.inv ▷ (w3 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ ((𝟙 (b0 ≫ r1 ≫ q2) ⊗≫ bnA.inv ▷ (q2) ⊗≫ (k1) ◁ bnK.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ b2) : b0 ≫ r1 ≫ q2 ⟶ k1 ≫ k2 ≫ b2) ▷ (𝟙 p13) ≫ (k1 ≫ k2 ≫ b2) ◁ eu.inv) ▷ (r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1 ≫ k2) ◁ (bnI.inv ▷ (w3 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [whisker_exchange (𝟙 (b0 ≫ r1 ≫ q2) ⊗≫ bnA.inv ▷ (q2) ⊗≫ (k1) ◁ bnK.inv ⊗≫ 𝟙 (k1 ≫ k2 ≫ b2) : b0 ≫ r1 ≫ q2 ⟶ k1 ≫ k2 ≫ b2) eu.inv]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ ((𝟙 (b2) ⊗≫ (b2) ◁ eu.inv ⊗≫ bnI.inv ▷ (w3) ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3)) ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ ((𝟙 (b2) ⊗≫ ek.inv ▷ (b2) ⊗≫ (k3) ◁ bnP.hom ⊗≫ 𝟙 (k3 ≫ b3 ≫ w3)) ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by rw [hMate]
    _ = 𝟙 (b0 ≫ t1 ≫ t2 ≫ t3 ≫ t4 ≫ c1 ≫ c2 ≫ c3) ⊗≫ (b0) ◁ (R0.inv ▷ (t4 ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1 ≫ r2) ◁ (tIL.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (b0 ≫ r1) ◁ (aN.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ bnA.inv ▷ (q2 ≫ r2' ≫ c1 ≫ c2 ≫ c3) ⊗≫ (k1) ◁ (bnK.inv ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2) ◁ (ek.inv ▷ (b2 ≫ r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3) ◁ (bnP.hom ▷ (r2' ≫ c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3) ◁ (pC.inv ▷ (c1 ≫ c2 ≫ c3)) ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3) ◁ ed.inv ⊗≫ (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1) ◁ (hd.hom ▷ (d1')) ⊗≫ 𝟙 (k1 ≫ k2 ≫ k3 ≫ b3 ≫ e1 ≫ e2 ≫ e3 ≫ c1 ≫ c2 ≫ c3 ≫ d1 ≫ d2 ≫ d2' ≫ d1') := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
