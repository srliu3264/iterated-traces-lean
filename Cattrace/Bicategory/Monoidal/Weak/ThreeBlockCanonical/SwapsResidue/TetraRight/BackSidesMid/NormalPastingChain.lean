import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.FrontBotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackSidesMid.NormalPastingTools
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackSidesMid.NormalPastingM1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackSidesMid.NormalPastingM2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackSidesMid.NormalPastingN1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackSidesMid.NormalPastingN2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackSidesMid.NormalPastingN3

/-!
# The right tetrahedron T2 of (Σ), region B3b (the intermediate chain of the lower back is the normal form): the pasting chain, composed (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region T2-B3b`, part `TetraRight/BackSidesMid/NormalPastingChain`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"). The statements
are the agent's.

The pasting lemma of region B3b (`tetraRightBackBotMid_eq_normal`, `TetraRight/BackSidesMid`) in a bare bicategory `C`: the segments
`NormalPastingM·`, `NormalPastingN·` composed, with the tool of `NormalPastingTools` and the mate step `counitSquare_insert_of_paste`
of `TetraRight/FrontBotPasting`. It is instantiated in `TetraRight/BackSidesMid/NormalHom`.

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

/-- **Pasting, region B3b of the lower back of T2: the whole chain** (bare bicategory). Letters and cells as in the module docstring. The intermediate chain and the normal form are the same 2-cell, given: the modification axiom `hX0` of `Ξ`; one triangle identity `hTriX`; the pasted form `hPaste` of "the cell of `b` at the inverse equivalence is the mate of the cell at the equivalence" (used through `counitSquare_insert_of_paste`, `TetraRight/FrontBotPasting`); the unit axioms `hUR`, `hUL` of `b`; the two pastings `hI0` of the cells of `b` at `f` and at `g` between the interchange cells. -/
theorem tetraRightBackBotMidNormal_pasting {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 : C}
    {S0 : o1 ⟶ o2}
    {bb : o2 ⟶ o3}
    {w1 : o3 ⟶ o4}
    {w2 : o4 ⟶ o5}
    {w3 : o5 ⟶ o6}
    {u1 : o4 ⟶ o3}
    {A0 : o1 ⟶ o7}
    {t1 : o7 ⟶ o8}
    {t2 : o8 ⟶ o9}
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
    {q3 : o15 ⟶ o18}
    {x2 : o18 ⟶ o5}
    {kl : o17 ⟶ o19}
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
    (eX : w1 ≫ u1 ≅ 𝟙 o3)
    (Xi : m1 ≫ m2 ≫ m3 ≅ aI ≫ bb ≫ w1)
    (srcNat : t3 ≫ m1 ≫ m2 ≫ m3 ≅ m1p ≫ m2p ≫ m3p ≫ v)
    (Xi2 : m1p ≫ m2p ≫ m3p ≅ aI0 ≫ bD ≫ wD)
    (hX : 𝟙 o4 ≅ u1 ≫ w1)
    (G3 : v ≫ w2 ≅ q3 ≫ x2)
    (eK : kl ≫ q1 ≅ 𝟙 o17)
    (bnAi : kp ≫ bW ≅ bD ≫ kl)
    (Fr : A0 ≫ t1 ≫ t2 ≫ aI0 ≫ kp ≅ c1 ≫ c2 ≫ c3)
    (TL : q1 ≫ wD ≫ q3 ≫ x2 ≫ w3 ≅ p4 ≫ tg2 ≫ tg3)
    (aNg : t3 ≫ aI ≅ aI0 ≫ s1o)
    (tILg : s1o ≅ s1)
    (eC : kp ≫ k ≅ 𝟙 o16)
    (bI : c4 ≫ k2 ≅ k ≫ s1)
    (tIRa : c5 ≅ k2)
    (bF : c5 ≫ bb ≅ bE ≫ p5)
    (bG : c4 ≫ bE ≅ bW ≫ p4)
    (tILp : p5 ≅ p5p)
    (bI2 : q1 ≫ gY ≅ p4 ≫ p5p)
    (tIRg : gYo ≅ gY)
    (aNG : gYo ≫ w1 ≅ wD ≫ v)
    (bUU : s1o ≫ bb ≅ bD ≫ gYo)
    (bnA : k ≫ bD ≅ bW ≫ q1)
    (bNg : s1 ≫ bb ≅ bD ≫ gY)
    (bFp : k2 ≫ bb ≅ bE ≫ p5p)
    (hX0 : (𝟙 (t3 ≫ m1 ≫ m2 ≫ m3) ⊗≫ (t3) ◁ Xi.hom ⊗≫ aNg.hom ▷ (bb ≫ w1) ⊗≫ (aI0) ◁ (bUU.hom ▷ (w1)) ⊗≫ (aI0 ≫ bD) ◁ aNG.hom ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v) : t3 ≫ m1 ≫ m2 ≫ m3 ⟶ aI0 ≫ bD ≫ wD ≫ v) = 𝟙 (t3 ≫ m1 ≫ m2 ≫ m3) ⊗≫ srcNat.hom ⊗≫ Xi2.hom ▷ (v) ⊗≫ 𝟙 (aI0 ≫ bD ≫ wD ≫ v))
    (hTriX : (𝟙 (w1) ⊗≫ eX.inv ▷ (w1) ⊗≫ (w1) ◁ hX.inv ⊗≫ 𝟙 (w1) : w1 ⟶ w1) = 𝟙 (w1))
    (hPaste : (𝟙 (bD) ⊗≫ eC.inv ▷ (bD) ⊗≫ (kp) ◁ bnA.hom ⊗≫ bnAi.hom ▷ (q1) ⊗≫ (bD) ◁ eK.hom ⊗≫ 𝟙 (bD) : bD ⟶ bD) = 𝟙 (bD))
    (hUR : (𝟙 (k2 ≫ bb) ⊗≫ tIRa.inv ▷ (bb) ⊗≫ bF.hom ⊗≫ (bE) ◁ tILp.hom ⊗≫ 𝟙 (bE ≫ p5p) : k2 ≫ bb ⟶ bE ≫ p5p) = 𝟙 (k2 ≫ bb) ⊗≫ bFp.hom ⊗≫ 𝟙 (bE ≫ p5p))
    (hI0 : (𝟙 (c4 ≫ k2 ≫ bb) ⊗≫ (c4) ◁ bFp.hom ⊗≫ bG.hom ▷ (p5p) ⊗≫ (bW) ◁ bI2.inv ⊗≫ 𝟙 (bW ≫ q1 ≫ gY) : c4 ≫ k2 ≫ bb ⟶ bW ≫ q1 ≫ gY) = 𝟙 (c4 ≫ k2 ≫ bb) ⊗≫ bI.hom ▷ (bb) ⊗≫ (k) ◁ bNg.hom ⊗≫ bnA.hom ▷ (gY) ⊗≫ 𝟙 (bW ≫ q1 ≫ gY))
    (hUL : (𝟙 (s1 ≫ bb) ⊗≫ bNg.hom ⊗≫ 𝟙 (bD ≫ gY) : s1 ≫ bb ⟶ bD ≫ gY) = 𝟙 (s1 ≫ bb) ⊗≫ tILg.inv ▷ (bb) ⊗≫ bUU.hom ⊗≫ (bD) ◁ tIRg.hom ⊗≫ 𝟙 (bD ≫ gY)) :
    (𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ t3 ≫ aI ≫ bb) ◁ (eX.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ t3) ◁ (Xi.inv ▷ (u1 ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (srcNat.hom ▷ (u1 ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (Xi2.hom ▷ (v ≫ u1 ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD ≫ wD ≫ v) ◁ (hX.inv ▷ (w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0 ≫ bD) ◁ (eK.inv ▷ (wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (bnAi.inv ▷ (q1 ≫ wD ≫ q3 ≫ x2 ≫ w3)) ⊗≫ Fr.hom ▷ (bW ≫ q1 ≫ wD ≫ q3 ≫ x2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) : S0 ≫ bb ≫ w1 ≫ w2 ≫ w3 ⟶ c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) =
      𝟙 (S0 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ P.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (A0 ≫ t1 ≫ t2) ◁ (aNg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (tILg.hom ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1 ≫ bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ Fr.hom ▷ (k ≫ s1 ≫ bb ≫ w1 ≫ w2 ≫ w3) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ (bI.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ (tIRa.inv ▷ (bb ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ (bF.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ (bG.hom ▷ (p5 ≫ w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4) ◁ (tILp.hom ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ (bI2.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (tIRg.inv ▷ (w1 ≫ w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1) ◁ (aNG.hom ▷ (w2 ≫ w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW ≫ q1 ≫ wD) ◁ (G3.hom ▷ (w3)) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ bW) ◁ TL.hom ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ bW ≫ p4 ≫ tg2 ≫ tg3) := by
  have hXi := tetraRightBackBotMidNormal_xi_transport_inv Xi srcNat Xi2 aNg bUU aNG hX0
  have hMate := counitSquare_insert_of_paste bnAi bnA eC eK hPaste
  have hMid := Eq.trans (tetraRightBackBotMidNormal_pasting_m1 P eX Xi srcNat Xi2 hX G3 eK bnAi Fr TL aNg bUU aNG eC bnA hXi hTriX hMate)
    ((tetraRightBackBotMidNormal_pasting_m2 P aNg bUU aNG G3 eC bnA Fr TL))
  have hNorm := Eq.trans (tetraRightBackBotMidNormal_pasting_n1 P aNg tILg eC Fr bI tIRa bF bG tILp bI2 tIRg aNG G3 TL bNg bnA bFp hUR hI0)
    (Eq.trans (tetraRightBackBotMidNormal_pasting_n2 P aNg tILg eC bI bNg bnA tIRg Fr aNG G3 TL bUU hUL)
    ((tetraRightBackBotMidNormal_pasting_n3 P aNg eC bUU tIRg bnA Fr aNG G3 TL)))
  exact hMid.trans hNorm.symm

end Pasting

end BraidedMonoidalBicategory

end Cattrace
