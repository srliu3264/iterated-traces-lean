import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The residue (Σ), middle tetrahedron T3, region BL: the pasting chain, segment A1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BL, part `TetraMid/BotLeft/PastingA1`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto,
proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the
monoidal symmetry map"). The statements are the agent's.

One segment of the pasting chain of region BL (`swapsResidue_tetraMid_bot_left`, `TetraMid/BotLeft`), in a bare bicategory `C` (free
letters, free isomorphisms between words, the facts used as hypotheses): the left side and the right side of BL are brought to
one common path; the segments compose in `TetraMid/BotLeft/PastingChain`. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_bot_left.py`
with `gen/pathgen.py` (every move: `bicategory` to a focused form of the composite, then one `rw`).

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

/-- **Pasting, region BL of the middle tetrahedron: the left side, segment 1** (bare bicategory; generated calc chain, `gen/gen_bot_left.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 23 cells is brought to one of 18 cells by 4 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hSplit1`, `hTr1`). -/
theorem swapsResidueTetraMidBotLeft_pasting_a1 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o20 o21 o22 o23 o24 o25 o26 o27 o28 o29 o30 o31 o32 o33 o34 : C}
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
    {y3 : o32 ⟶ o29}
    {y4 : o29 ⟶ o9}
    {y4p : o30 ⟶ o28}
    {z1 : o25 ⟶ o33}
    {z2 : o33 ⟶ o31}
    {z3 : o33 ⟶ o34}
    {z4 : o34 ⟶ o32}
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
    (bnD : c5 ≫ gm0 ≅ a5 ≫ u2i)
    (hN : 𝟙 o1 ≅ n1o ≫ n1oi)
    (core0 : n1oi ≫ a1 ≫ c3o ≫ gm0 ≫ u1i ≅ n2o)
    (bnC : c4 ≫ gm ≅ gm0 ≫ m4)
    (hSplit1 : (𝟙 (a5 ≫ wr) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) : a5 ≫ wr ⟶ c5 ≫ c4 ≫ gm) = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm))
    (hTr1 : (𝟙 (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1) ⊗≫ (a1 ≫ c3o) ◁ (bnC.inv ▷ (g1)) ⊗≫ (a1) ◁ (aNf.inv ▷ (gm ≫ g1)) ⊗≫ (a1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1)) ⊗≫ (m1 ≫ n1) ◁ coreL.hom ⊗≫ tILf.inv ▷ (n1 ≫ n2) ⊗≫ asN.hom ▷ (n2) ⊗≫ (n1o) ◁ bnM.hom ⊗≫ 𝟙 (n1o ≫ n2o ≫ m3) : a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1 ⟶ n1o ≫ n2o ≫ m3) = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ m3)) :
    (𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (tRCr.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (c4 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) : a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11 ⟶ n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) =
      𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by
  calc 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnRho.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (tRCr.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (c4 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)
      = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ ((𝟙 (a5 ≫ wr) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm)) ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (c4 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ ((𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm)) ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (c4 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [hSplit1]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (((a3 ≫ a4 ≫ c5) ◁ bnC.inv ≫ pR.hom ▷ (c4 ≫ gm)) ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ ((pR.hom ▷ (gm0 ≫ m4) ≫ (c1 ≫ c3o) ◁ bnC.inv) ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (aNf.inv ▷ (gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ c1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c2 ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [whisker_exchange pR.hom bnC.inv]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (((a2 ≫ c1) ◁ (𝟙 (c3o ≫ gm0 ≫ m4) ⊗≫ (c3o) ◁ bnC.inv ⊗≫ aNf.inv ▷ (gm) ⊗≫ tIRf.hom ▷ (c3 ≫ gm) ⊗≫ 𝟙 (c2 ≫ c3 ≫ gm) : c3o ≫ gm0 ≫ m4 ⟶ c2 ≫ c3 ≫ gm) ≫ hB.inv ▷ (c2 ≫ c3 ≫ gm)) ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ ((hB.inv ▷ (c3o ≫ gm0 ≫ m4) ≫ (𝟙 o2) ◁ (𝟙 (c3o ≫ gm0 ≫ m4) ⊗≫ (c3o) ◁ bnC.inv ⊗≫ aNf.inv ▷ (gm) ⊗≫ tIRf.hom ▷ (c3 ≫ gm) ⊗≫ 𝟙 (c2 ≫ c3 ≫ gm) : c3o ≫ gm0 ≫ m4 ⟶ c2 ≫ c3 ≫ gm)) ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (m1 ≫ n1) ◁ (coreL.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ tILf.inv ▷ (n1 ≫ n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ asN.hom ▷ (n2 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (bnM.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [whisker_exchange hB.inv (𝟙 (c3o ≫ gm0 ≫ m4) ⊗≫ (c3o) ◁ bnC.inv ⊗≫ aNf.inv ▷ (gm) ⊗≫ tIRf.hom ▷ (c3 ≫ gm) ⊗≫ 𝟙 (c2 ≫ c3 ≫ gm) : c3o ≫ gm0 ≫ m4 ⟶ c2 ≫ c3 ≫ gm)]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (𝟙 (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1) ⊗≫ (a1 ≫ c3o) ◁ (bnC.inv ▷ (g1)) ⊗≫ (a1) ◁ (aNf.inv ▷ (gm ≫ g1)) ⊗≫ (a1) ◁ (tIRf.hom ▷ (c3 ≫ gm ≫ g1)) ⊗≫ bnF1.inv ▷ (c3 ≫ gm ≫ g1) ⊗≫ (m1) ◁ (hL.hom ▷ (bp ≫ c3 ≫ gm ≫ g1)) ⊗≫ (m1 ≫ n1) ◁ coreL.hom ⊗≫ tILf.inv ▷ (n1 ≫ n2) ⊗≫ asN.hom ▷ (n2) ⊗≫ (n1o) ◁ bnM.hom ⊗≫ 𝟙 (n1o ≫ n2o ≫ m3)) ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (𝟙 (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ m3)) ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [hTr1]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
