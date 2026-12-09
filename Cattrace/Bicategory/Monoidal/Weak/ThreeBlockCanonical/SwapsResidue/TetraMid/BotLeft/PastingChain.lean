import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingTools
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingA1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingA2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingA3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingA4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingA5
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingB1
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingB2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraMid.BotLeft.PastingB3

/-!
# The residue (Σ), middle tetrahedron T3, region BL: the pasting chain, composed (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BL, part `TetraMid/BotLeft/PastingChain`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto,
proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the
monoidal symmetry map"). The statements are the agent's.

The pasting lemma of region BL (`swapsResidue_tetraMid_bot_left`, `TetraMid/BotLeft`) in a bare bicategory `C` (free letters, free
isomorphisms between words, the facts used as hypotheses): the segments `TetraMid/BotLeft/PastingA·`, `PastingB·` composed, with the
tools of `TetraMid/BotLeft/PastingTools`. No tactic beyond the composition; it is instantiated in `TetraMid/BotLeft/Hom`.

Letters (instantiated in `TetraMid/BotLeft/Hom` at the six strands; `Bz = Z ⊗ X'`, `Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `U = Bz ⊗ X`, `V = Bx ⊗ Y`,
`D = X' ⊗ Bx`, `Ex`, `Ey`, `Ez` the pairs; `f₁ = a•_{Bz,X,Y'}`, `f₂ = a_{Z,X',Bx}`, `ρ = a•_{Bz,Bx,Y} ⊙ (f₁ ⊗ U_Y)`, `σ = a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y)`):
`a1 ≫ … ≫ a11` the source word of the middle tetrahedron (`a1 = b_{By,Bz⊗Bx}`, `a5 = b_{Bz⊗V,Z'}`, `a10 = b_{Ez,Ex⊗Ey}`); `c·`, `m·`, `g·`, `n·`
the letters around the core at `U ⊗ Y'` (whiskerings of `f₁`, associators, `bp = b_{By,U⊗Y'}`, `gm = b_{(U⊗Y')⊗Y,Z'}`); `p·`, `q·`, `z·`, `b2`, `gm2`
those around the core at `Z ⊗ D` (whiskerings of `f₂`); `gm0 = b_{(Bz⊗Bx)⊗Y,Z'}`, `n1o`, `n1oi`, `n2o`, `c3o`, `u1`, `u1i`, `u2`, `u2i` those around
the core at `Bz ⊗ Bx`; `vr`, `wr`, `vs`, `ws` the whiskerings of `ρ`, `σ`; `x·`, `y·` the letters behind the last braiding. Cells: `PAB` the
rebracketing behind the braiding of `Z'`, `pR = pentRev Bz Bx Y Z'`, `Mid = swapsResidueLinkRightMid`, `coreL`, `core0`, `coreR` the core of
brick G at `U ⊗ Y'`, `Bz ⊗ Bx`, `Z ⊗ D`; `bn·` pseudonaturality cells of `b`; `aN·`, `asN·` those of `a•`, `a`; `tRC·`, `tLC·`, `tIR·`, `tIL·`
tensorators and unit constraints; `h·` units, `e·` counits of adjoint equivalences.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, region BL of the middle tetrahedron: the whole chain** (bare bicategory). Letters and cells as in the module docstring. The left side (twenty-three cells) and the right side (the frame and the head, twenty-one cells) are the same 2-cell, given the composition axiom of `b` at the two words `ρ`, `σ` (`hS1`, `hS2`), the slot transports of the core along `f₁` and `f₂` (`hTr1`, `hTr2f`), the modification axiom of the unit of `a` at `f₂` (`hE`), two triangle identities (`hTriU0`, `hTriV0`) and the mate of the cell of `b` at `a•_{Z',Z,D}` (`hM`): the segments of the two chains composed, with the tools of `TetraMid/BotLeft/PastingTools` for their hypotheses. -/
theorem swapsResidueTetraMidBotLeft_pasting {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 o28 o29 o30 o31 o32 o33 o34 o35 o36 : C}
    {a1 : o1 ⟶ o2}
    {a2 : o2 ⟶ o3}
    {a3 : o3 ⟶ o4}
    {a4 : o4 ⟶ o5}
    {a5 : o5 ⟶ o6}
    {a6 : o6 ⟶ o7}
    {a7 : o7 ⟶ o8}
    {a8 : o8 ⟶ o9}
    {a9 : o9 ⟶ o10}
    {a10 : o10 ⟶ o11}
    {a11 : o11 ⟶ o12}
    {c1 : o3 ⟶ o2}
    {c2 : o2 ⟶ o13}
    {c2o : o2 ⟶ o13}
    {c3 : o13 ⟶ o14}
    {c3o : o2 ⟶ o15}
    {c4 : o15 ⟶ o14}
    {c5 : o5 ⟶ o15}
    {vr : o5 ⟶ o14}
    {wr : o6 ⟶ o16}
    {gm : o14 ⟶ o16}
    {gm0 : o15 ⟶ o17}
    {gm2 : o18 ⟶ o19}
    {g1 : o16 ⟶ o20}
    {g2 : o20 ⟶ o21}
    {g3 : o21 ⟶ o22}
    {g4 : o22 ⟶ o23}
    {g5 : o23 ⟶ o10}
    {m1 : o1 ⟶ o24}
    {m1o : o1 ⟶ o24}
    {m2 : o25 ⟶ o26}
    {m3 : o27 ⟶ o20}
    {m4 : o17 ⟶ o16}
    {bp : o24 ⟶ o13}
    {n1 : o24 ⟶ o26}
    {n1i : o26 ⟶ o24}
    {n2 : o26 ⟶ o20}
    {n1o : o1 ⟶ o25}
    {n1oi : o25 ⟶ o1}
    {n2o : o25 ⟶ o27}
    {u1 : o27 ⟶ o17}
    {u1i : o17 ⟶ o27}
    {u2 : o17 ⟶ o6}
    {u2i : o6 ⟶ o17}
    {x1 : o9 ⟶ o28}
    {x2 : o28 ⟶ o11}
    {x1p : o29 ⟶ o30}
    {y1 : o27 ⟶ o31}
    {y2 : o31 ⟶ o32}
    {y2i : o32 ⟶ o31}
    {y3 : o32 ⟶ o29}
    {y4 : o29 ⟶ o9}
    {y4p : o30 ⟶ o28}
    {z1 : o25 ⟶ o33}
    {z2 : o33 ⟶ o31}
    {z3 : o33 ⟶ o34}
    {z3i : o34 ⟶ o33}
    {z4 : o34 ⟶ o32}
    {p1 : o1 ⟶ o35}
    {p1o : o1 ⟶ o35}
    {p2 : o2 ⟶ o36}
    {p2o : o2 ⟶ o36}
    {p4 : o17 ⟶ o19}
    {p5 : o15 ⟶ o18}
    {vs : o5 ⟶ o18}
    {ws : o6 ⟶ o19}
    {b2 : o35 ⟶ o36}
    {q0 : o33 ⟶ o35}
    {nQ : o35 ⟶ o33}
    {q1 : o19 ⟶ o31}
    {q3 : o36 ⟶ o18}
    (PAB : wr ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≅ a6 ≫ a7 ≫ a8 ≫ a9)
    (bnRho : vr ≫ gm ≅ a5 ≫ wr)
    (tRCr : c5 ≫ c4 ≅ vr)
    (pR : a3 ≫ a4 ≫ c5 ≅ c1 ≫ c3o)
    (aNf : c2o ≫ c3 ≅ c3o ≫ c4)
    (tIRf : c2o ≅ c2)
    (hB : 𝟙 o2 ≅ a2 ≫ c1)
    (bnF1 : m1 ≫ bp ≅ a1 ≫ c2)
    (hL : 𝟙 o24 ≅ n1 ≫ n1i)
    (coreL : n1i ≫ bp ≫ c3 ≫ gm ≫ g1 ≅ n2)
    (tILf : m1o ≅ m1)
    (asN : m1o ≫ n1 ≅ n1o ≫ m2)
    (bnM : m2 ≫ n2 ≅ n2o ≫ m3)
    (hU : 𝟙 o27 ≅ u1 ≫ u1i)
    (aNz : m4 ≫ g1 ≅ u1i ≫ m3)
    (hV : 𝟙 o17 ≅ u2 ≫ u2i)
    (tLCr : u2i ≫ m4 ≅ wr)
    (bnPhi : a9 ≫ a10 ≅ x1 ≫ x2)
    (Mid : u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8 ≅ y1 ≫ y2 ≫ y3 ≫ y4)
    (bnG : y4 ≫ x1 ≅ x1p ≫ y4p)
    (bnZ1 : z1 ≫ z2 ≅ n2o ≫ y1)
    (bnZ2 : z3 ≫ z4 ≅ z2 ≫ y2)
    (eV : u2i ≫ u2 ≅ 𝟙 o6)
    (eU : u1i ≫ u1 ≅ 𝟙 o17)
    (aNz2 : p4 ≫ q1 ≅ u1i ≫ y1)
    (tLCs : u2i ≫ p4 ≅ ws)
    (bnSig : vs ≫ gm2 ≅ a5 ≫ ws)
    (tRCs : c5 ≫ p5 ≅ vs)
    (aNf2 : p2o ≫ q3 ≅ c3o ≫ p5)
    (tIRf2 : p2o ≅ p2)
    (bnF2 : p1 ≫ b2 ≅ a1 ≫ p2)
    (tILf2 : p1o ≅ p1)
    (hN : 𝟙 o1 ≅ n1o ≫ n1oi)
    (aNy : z1 ≫ q0 ≅ n1oi ≫ p1o)
    (eY : z3 ≫ z3i ≅ 𝟙 o33)
    (coreR : q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≅ z2)
    (bnH : z3i ≫ z2 ≅ z4 ≫ y2i)
    (hW : 𝟙 o32 ≅ y2i ≫ y2)
    (bnD : c5 ≫ gm0 ≅ a5 ≫ u2i)
    (bnC : c4 ≫ gm ≅ gm0 ≫ m4)
    (bnC2 : p5 ≫ gm2 ≅ gm0 ≫ p4)
    (core0 : n1oi ≫ a1 ≫ c3o ≫ gm0 ≫ u1i ≅ n2o)
    (hQ : 𝟙 o35 ≅ nQ ≫ q0)
    (asN2 : p1o ≫ nQ ≅ n1o ≫ z1)
    (hS1 : (𝟙 (vr ≫ gm) ⊗≫ bnRho.hom ⊗≫ 𝟙 (a5 ≫ wr) : vr ≫ gm ⟶ a5 ≫ wr) = 𝟙 (vr ≫ gm) ⊗≫ tRCr.inv ▷ (gm) ⊗≫ (c5) ◁ bnC.hom ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ 𝟙 (a5 ≫ wr))
    (hS2 : (𝟙 (vs ≫ gm2) ⊗≫ bnSig.hom ⊗≫ 𝟙 (a5 ≫ ws) : vs ≫ gm2 ⟶ a5 ≫ ws) = 𝟙 (vs ≫ gm2) ⊗≫ tRCs.inv ▷ (gm2) ⊗≫ (c5) ◁ bnC2.hom ⊗≫ bnD.hom ▷ (p4) ⊗≫ (a5) ◁ tLCs.hom ⊗≫ 𝟙 (a5 ≫ ws))
    (hTr1 : (𝟙 (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1) ⊗≫ (a1 ≫ c3o) ◁ (bnC.inv ▷ (g1)) ⊗≫ (a1) ◁ (aNf.inv ▷ (gm ≫ g1)) ⊗≫ (a1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1)) ⊗≫ (m1 ≫ n1) ◁ coreL.hom ⊗≫ tILf.inv ▷ (n1 ≫ n2) ⊗≫ asN.hom ▷ (n2) ⊗≫ (n1o) ◁ bnM.hom ⊗≫ 𝟙 (n1o ≫ n2o ≫ m3) : a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1 ⟶ n1o ≫ n2o ≫ m3) = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ m3))
    (hTr2f : (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ 𝟙 (n1o ≫ n2o ≫ y1) : a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1 ⟶ n1o ≫ n2o ≫ y1) = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz2.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ y1) ⊗≫ (n1o) ◁ (core0.hom ▷ (y1)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ y1))
    (hE : (𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ 𝟙 (n1o ≫ n1oi ≫ p1o) : p1o ⟶ n1o ≫ n1oi ≫ p1o) = 𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ 𝟙 (n1o ≫ n1oi ≫ p1o))
    (hTriU0 : (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ 𝟙 (u1i) : u1i ⟶ u1i) = 𝟙 (u1i))
    (hTriV0 : (𝟙 (u2i) ⊗≫ (u2i) ◁ hV.hom ⊗≫ eV.hom ▷ (u2i) ⊗≫ 𝟙 (u2i) : u2i ⟶ u2i) = 𝟙 (u2i))
    (hM : (𝟙 (z3 ≫ z4) ⊗≫ bnZ2.hom ⊗≫ 𝟙 (z2 ≫ y2) : z3 ≫ z4 ⟶ z2 ≫ y2) = 𝟙 (z3 ≫ z4) ⊗≫ (z3 ≫ z4) ◁ hW.hom ⊗≫ (z3) ◁ (bnH.inv ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ 𝟙 (z2 ≫ y2)) :
    (𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (tRCr.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (c4 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) : a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11 ⟶ n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) =
      𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCs.hom ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnSig.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (tRCs.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by
  have hSplit1 := swapsResidueTetraMidBotLeft_split_inv bnRho tRCr tLCr bnD bnC hS1
  have hSplit2 := swapsResidueTetraMidBotLeft_split_inv bnSig tRCs tLCs bnD bnC2 hS2
  have hTriU := swapsResidueTetraMidBotLeft_zigzag_insert hU eU hTriU0
  have hTriV := swapsResidueTetraMidBotLeft_zigzag_insert hV eV hTriV0
  have hEta2 := swapsResidueTetraMidBotLeft_unit_modif hN aNy hQ asN2 hE
  have hTr2 := swapsResidueTetraMidBotLeft_transport_shift bnC2 aNf2 tIRf2 bnF2 hQ coreR tILf2 asN2 bnZ1 aNz2 hN core0 hTr2f
  have hMate := swapsResidueTetraMidBotLeft_mate_inv bnZ2 eY bnH hW hM
  have hA := Eq.trans (swapsResidueTetraMidBotLeft_pasting_a1 (a11 := a11) PAB bnRho tRCr pR aNf tIRf hB bnF1 hL coreL tILf asN bnM hU aNz hV tLCr bnPhi Mid bnG bnZ1 bnZ2 bnD hN core0 bnC hSplit1 hTr1)
    (Eq.trans (swapsResidueTetraMidBotLeft_pasting_a2 (a11 := a11) PAB tLCr bnD pR hB aNz hN core0 hU hV bnPhi Mid bnG bnZ1 bnZ2 eU hTriU)
    (Eq.trans (swapsResidueTetraMidBotLeft_pasting_a3 (a11 := a11) PAB tLCr bnD pR hB hN eU core0 hV bnPhi Mid bnG bnZ1 bnZ2 eV hTriV)
    (Eq.trans (swapsResidueTetraMidBotLeft_pasting_a4 (a11 := a11) PAB tLCr eV eU bnD pR hB hN core0 bnPhi Mid bnG bnZ1 bnZ2)
    ((swapsResidueTetraMidBotLeft_pasting_a5 (a11 := a11) eV eU bnD pR hB hN core0 bnPhi Mid bnG bnZ1 bnZ2 eY bnH hW hMate)))))
  have hB := Eq.trans (swapsResidueTetraMidBotLeft_pasting_b1 (a11 := a11) bnPhi eV eU Mid bnG aNz2 tLCs bnSig tRCs pR hB aNf2 tIRf2 bnF2 tILf2 hN aNy eY coreR bnH hW bnD bnC2 hQ asN2 hSplit2 hEta2)
    (Eq.trans (swapsResidueTetraMidBotLeft_pasting_b2 (a11 := a11) bnPhi eV eU Mid bnG aNz2 bnD pR hB bnC2 aNf2 tIRf2 bnF2 tILf2 hQ asN2 eY coreR bnH hW hN core0 bnZ1 hTr2)
    ((swapsResidueTetraMidBotLeft_pasting_b3 (a11 := a11) bnPhi eV eU Mid bnG bnD pR hB aNz2 hN core0 bnZ1 eY bnH hW)))
  exact hA.trans hB.symm

end Pasting

end BraidedMonoidalBicategory

end Cattrace
