import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackPreFrontBot.PastingTools
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackPreFrontBot.PastingV1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackPreFrontBot.PastingV2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackPreFrontBot.PastingV3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackPreFrontBot.PastingV4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.BackPreFrontBot.PastingB1

/-!
# The right tetrahedron T2 of (Σ), junction J6 of the pre cells: the pasting chain, composed (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), junction J6 of region T2-B5`, part `TetraRight/BackPreFrontBot/PastingChain`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map"). The statements
are the agent's.

The pasting lemma of junction J6 (`tetraRightBackPre_viaFront_eq_bot`, `TetraRight/BackPreFrontBot`) in a bare bicategory `C`: the
segments `PastingV·`, `PastingB1` composed, with the tools of `PastingTools`. It is instantiated in `TetraRight/BackPreFrontBot/Hom`.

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

/-- **Pasting, junction J6 of the pre cells of T2: the whole chain** (bare bicategory). Letters and cells as in the module docstring. The via-front form and the lower pre cell are the same 2-cell, given: the conversion `hWL` of the square of `a•` under `U_Y ⊗ −`; the modification axioms `hE` of the unit of `a`, `hPrism` of the pentagon cell `pentRev`, `hC0` of the whiskered counit; the unit-constraint conversions `hNB`, `hNg` of two squares of `a•`; the square of `a ⊗ U` at identities as the interchange (`c7`); the nested unit constraints in two layers (`u1`, `u2`). -/
theorem tetraRightBackPreFrontBot_pasting {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 : C}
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
    {ss : o11 ⟶ o2}
    {yy : o9 ⟶ o10}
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
    (aNg : t3 ≫ aI ≅ aI0 ≫ s1o)
    (tILg : s1o ≅ s1)
    (eC : kp ≫ k ≅ 𝟙 o11)
    (pRD : t2 ≫ aI0 ≫ kp ≅ A1i ≫ e1)
    (hA : 𝟙 o12 ≅ A1 ≫ A1i)
    (bI : c4 ≫ k2 ≅ k ≫ s1)
    (aNh : r1 ≫ A2i ≅ A1i ≫ h1o)
    (aNBp : h1o ≫ e2 ≅ e1 ≫ yy)
    (wL : r1 ≫ r2 ≅ t2 ≫ rr)
    (aNm : rr ≫ aI ≅ aI0 ≫ ss)
    (wR : ss ≫ k2p ≅ kp ≫ yy)
    (wRp : yy ≫ k2 ≅ k ≫ ss)
    (tY : t3 ≅ rr)
    (uS : ss ≅ s1o)
    (uLi : s1 ≅ ss)
    (uR : c4 ≅ yy)
    (uT : yy ≅ c4o)
    (hWL : (𝟙 (t2 ≫ t3) ⊗≫ tLCa.hom ⊗≫ V13.hom ⊗≫ tLCb.inv ⊗≫ 𝟙 (r1 ≫ r2) : t2 ≫ t3 ⟶ r1 ≫ r2) = 𝟙 (t2 ≫ t3) ⊗≫ (t2) ◁ tY.hom ⊗≫ wL.inv ⊗≫ 𝟙 (r1 ≫ r2))
    (hE : (𝟙 (h1o) ⊗≫ (h1o) ◁ hA2.hom ⊗≫ asNh.hom ▷ (A2i) ⊗≫ (A1) ◁ aNh.hom ⊗≫ 𝟙 (A1 ≫ A1i ≫ h1o) : h1o ⟶ A1 ≫ A1i ≫ h1o) = 𝟙 (h1o) ⊗≫ hA.hom ▷ (h1o) ⊗≫ 𝟙 (A1 ≫ A1i ≫ h1o))
    (hNB : (𝟙 (h1o ≫ e2) ⊗≫ tILh.hom ▷ (e2) ⊗≫ aNB.hom ⊗≫ 𝟙 (e1 ≫ c4o) : h1o ≫ e2 ⟶ e1 ≫ c4o) = 𝟙 (h1o ≫ e2) ⊗≫ aNBp.hom ⊗≫ (e1) ◁ uT.hom ⊗≫ 𝟙 (e1 ≫ c4o))
    (hPrism : (𝟙 (r1 ≫ r2 ≫ aI ≫ k2p) ⊗≫ (r1) ◁ pRE.hom ⊗≫ aNh.hom ▷ (e2) ⊗≫ (A1i) ◁ aNBp.hom ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy) : r1 ≫ r2 ≫ aI ≫ k2p ⟶ A1i ≫ e1 ≫ yy) = 𝟙 (r1 ≫ r2 ≫ aI ≫ k2p) ⊗≫ wL.hom ▷ (aI ≫ k2p) ⊗≫ (t2) ◁ (aNm.hom ▷ (k2p)) ⊗≫ (t2 ≫ aI0) ◁ wR.hom ⊗≫ pRD.hom ▷ (yy) ⊗≫ 𝟙 (A1i ≫ e1 ≫ yy))
    (hNg : (𝟙 (t3 ≫ aI) ⊗≫ aNg.hom ⊗≫ 𝟙 (aI0 ≫ s1o) : t3 ≫ aI ⟶ aI0 ≫ s1o) = 𝟙 (t3 ≫ aI) ⊗≫ tY.hom ▷ (aI) ⊗≫ aNm.hom ⊗≫ (aI0) ◁ uS.hom ⊗≫ 𝟙 (aI0 ≫ s1o))
    (hC0 : (𝟙 (ss ≫ k2p ≫ k2) ⊗≫ wR.hom ▷ (k2) ⊗≫ (kp) ◁ wRp.hom ⊗≫ eC.hom ▷ (ss) ⊗≫ 𝟙 (ss) : ss ≫ k2p ≫ k2 ⟶ ss) = 𝟙 (ss ≫ k2p ≫ k2) ⊗≫ (ss) ◁ eC2.hom ⊗≫ 𝟙 (ss))
    (c7 : (𝟙 (c4 ≫ k2) ⊗≫ uR.hom ▷ (k2) ⊗≫ wRp.hom ⊗≫ 𝟙 (k ≫ ss) : c4 ≫ k2 ⟶ k ≫ ss) = 𝟙 (c4 ≫ k2) ⊗≫ bI.hom ⊗≫ (k) ◁ uLi.hom ⊗≫ 𝟙 (k ≫ ss))
    (u1 : (𝟙 (ss) ⊗≫ uLi.inv ⊗≫ 𝟙 (s1) : ss ⟶ s1) = 𝟙 (ss) ⊗≫ uS.hom ⊗≫ tILg.hom ⊗≫ 𝟙 (s1))
    (u2 : (𝟙 (yy) ⊗≫ uR.inv ⊗≫ 𝟙 (c4) : yy ⟶ c4) = 𝟙 (yy) ⊗≫ uT.hom ⊗≫ tILB.hom ⊗≫ 𝟙 (c4)) :
    (𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1) ◁ (tLCa.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (V13.hom ▷ (aI)) ⊗≫ (A0 ≫ t1) ◁ (tLCb.inv ▷ (aI)) ⊗≫ asNf.inv ▷ (r1 ≫ r2 ≫ aI) ⊗≫ tILf.hom ▷ (A1 ≫ r1 ≫ r2 ≫ aI) ⊗≫ (d1) ◁ (asNh.inv ▷ (r2 ≫ aI)) ⊗≫ (d1) ◁ (tILh.hom ▷ (A2 ≫ r2 ≫ aI)) ⊗≫ (d1 ≫ h1 ≫ A2 ≫ r2 ≫ aI) ◁ eC2.inv ⊗≫ (d1 ≫ h1 ≫ A2) ◁ (pRE.hom ▷ (k2)) ⊗≫ (d1 ≫ h1) ◁ (hA2.inv ▷ (e2 ≫ k2)) ⊗≫ (d1) ◁ (aNB.hom ▷ (k2)) ⊗≫ (d1 ≫ e1) ◁ (tILB.hom ▷ (k2)) ⊗≫ pCD.inv ▷ (c4 ≫ k2) ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) : S0 ⟶ c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) =
      𝟙 (S0) ⊗≫ P.hom ⊗≫ (A0 ≫ t1 ≫ t2) ◁ aNg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ tILg.hom ⊗≫ (A0 ≫ t1 ≫ t2 ≫ aI0) ◁ (eC.inv ▷ (s1)) ⊗≫ asNf.inv ▷ (t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ tILf.hom ▷ (A1 ≫ t2 ≫ aI0 ≫ kp ≫ k ≫ s1) ⊗≫ (d1 ≫ A1) ◁ (pRD.hom ▷ (k ≫ s1)) ⊗≫ (d1) ◁ (hA.inv ▷ (e1 ≫ k ≫ s1)) ⊗≫ pCD.inv ▷ (k ≫ s1) ⊗≫ (c1 ≫ c2 ≫ c3) ◁ bI.inv ⊗≫ (c1 ≫ c2 ≫ c3 ≫ c4) ◁ tIRa.inv ⊗≫ 𝟙 (c1 ≫ c2 ≫ c3 ≫ c4 ≫ c5) := by
  have hMateU := tetraRightBackPreFrontBot_mate_unit asNh hA2 aNh hA hE
  have hPrismInv := tetraRightBackPreFrontBot_prism_inv wL pRE aNh aNBp aNm wR pRD hPrism
  have hCi := tetraRightBackPreFrontBot_counit_insert eC2 wR wRp eC hC0
  have c7p := tetraRightBackPreFrontBot_interchange_unit wRp uLi bI uR uT tILB c7 u2
  have hInt := tetraRightBackPreFrontBot_counit_interchange eC2 wR uT tILB uS tILg eC bI wRp uLi hCi c7p u1
  have hVia := Eq.trans (tetraRightBackPreFrontBot_pasting_v1 P tLCa V13 tLCb asNf tILf asNh tILh eC2 pRE hA2 aNB tILB pCD tIRa tY wL aNh hA hWL hMateU)
    (Eq.trans (tetraRightBackPreFrontBot_pasting_v2 P tY wL asNf tILf eC2 pRE aNh hA tILh aNB tILB pCD tIRa aNm wR pRD uT aNBp hNB hPrismInv)
    (Eq.trans (tetraRightBackPreFrontBot_pasting_v3 P tY asNf tILf eC2 aNm wR pRD hA uT tILB pCD tIRa uS tILg eC bI hInt)
    ((tetraRightBackPreFrontBot_pasting_v4 P tY asNf tILf aNm uS tILg eC bI pRD hA pCD tIRa))))
  have hBot := (tetraRightBackPreFrontBot_pasting_b1 P aNg tILg eC asNf tILf pRD hA pCD bI tIRa tY aNm uS hNg)
  exact hVia.trans hBot.symm

end Pasting

end BraidedMonoidalBicategory

end Cattrace
