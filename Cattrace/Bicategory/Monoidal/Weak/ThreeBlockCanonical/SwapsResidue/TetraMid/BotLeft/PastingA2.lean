import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The residue (Σ), middle tetrahedron T3, region BL: the pasting chain, segment A2 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BL, part `TetraMid/BotLeft/PastingA2`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto,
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

/-- **Pasting, region BL of the middle tetrahedron: the left side, segment 2** (bare bicategory; generated calc chain, `gen/gen_bot_left.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 18 cells is brought to one of 16 cells by 4 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hTriU`). -/
theorem swapsResidueTetraMidBotLeft_pasting_a2 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o15 o16 o17 o20 o21 o22 o23 o27 o25 o28 o29 o30 o31 o32 o33 o34 : C}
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
    {c3o : o2 ⟶ o15}
    {c5 : o5 ⟶ o15}
    {wr : o6 ⟶ o16}
    {gm0 : o15 ⟶ o17}
    {g1 : o16 ⟶ o20}
    {g2 : o20 ⟶ o21}
    {g3 : o21 ⟶ o22}
    {g4 : o22 ⟶ o23}
    {g5 : o23 ⟶ o10}
    {m3 : o27 ⟶ o20}
    {m4 : o17 ⟶ o16}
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
    (tLCr : u2i ≫ m4 ≅ wr)
    (bnD : c5 ≫ gm0 ≅ a5 ≫ u2i)
    (pR : a3 ≫ a4 ≫ c5 ≅ c1 ≫ c3o)
    (hB : 𝟙 o2 ≅ a2 ≫ c1)
    (aNz : m4 ≫ g1 ≅ u1i ≫ m3)
    (hN : 𝟙 o1 ≅ n1o ≫ n1oi)
    (core0 : n1oi ≫ a1 ≫ c3o ≫ gm0 ≫ u1i ≅ n2o)
    (hU : 𝟙 o27 ≅ u1 ≫ u1i)
    (hV : 𝟙 o17 ≅ u2 ≫ u2i)
    (bnPhi : a9 ≫ a10 ≅ x1 ≫ x2)
    (Mid : u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8 ≅ y1 ≫ y2 ≫ y3 ≫ y4)
    (bnG : y4 ≫ x1 ≅ x1p ≫ y4p)
    (bnZ1 : z1 ≫ z2 ≅ n2o ≫ y1)
    (bnZ2 : z3 ≫ z4 ≅ z2 ≫ y2)
    (eU : u1i ≫ u1 ≅ 𝟙 o17)
    (hTriU : (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) : u1i ⟶ u1i ≫ u1 ≫ u1i) = 𝟙 (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i)) :
    (𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) : a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11 ⟶ n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) =
      𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ (eU.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o) ◁ (core0.hom ▷ (u1 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by
  calc 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (core0.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o) ◁ (hU.hom ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)
      = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ ((core0.hom ▷ (𝟙 o27) ≫ (n2o) ◁ hU.hom) ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o) ◁ (((n1oi ≫ a1 ≫ c3o ≫ gm0 ≫ u1i) ◁ hU.hom ≫ core0.hom ▷ (u1 ≫ u1i)) ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [← whisker_exchange core0.hom hU.hom]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ ((𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i)) ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o) ◁ (core0.hom ▷ (u1 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ (aNz.hom ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ ((𝟙 (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i)) ▷ (m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o) ◁ (core0.hom ▷ (u1 ≫ u1i ≫ m3 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [hTriU]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ ((a1 ≫ c3o ≫ gm0) ◁ aNz.hom ≫ (𝟙 (a1 ≫ c3o ≫ gm0) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ eU.inv ⊗≫ (n1o) ◁ (core0.hom ▷ (u1)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ u1) : a1 ≫ c3o ≫ gm0 ⟶ n1o ≫ n2o ≫ u1) ▷ (u1i ≫ m3)) ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ ((𝟙 (a1 ≫ c3o ≫ gm0) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ eU.inv ⊗≫ (n1o) ◁ (core0.hom ▷ (u1)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ u1) : a1 ≫ c3o ≫ gm0 ⟶ n1o ≫ n2o ≫ u1) ▷ (m4 ≫ g1) ≫ (n1o ≫ n2o ≫ u1) ◁ aNz.hom) ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (aNz.inv ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [whisker_exchange (𝟙 (a1 ≫ c3o ≫ gm0) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ eU.inv ⊗≫ (n1o) ◁ (core0.hom ▷ (u1)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ u1) : a1 ≫ c3o ≫ gm0 ⟶ n1o ≫ n2o ≫ u1) aNz.hom]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ (eU.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o) ◁ (core0.hom ▷ (u1 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ ((aNz.hom ≫ aNz.inv) ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ (eU.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o) ◁ (core0.hom ▷ (u1 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ ((𝟙 (m4 ≫ g1)) ▷ (g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (PAB.inv ▷ (a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCr.inv ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11) ⊗≫ (n1o ≫ n1oi ≫ a1 ≫ c3o ≫ gm0) ◁ (eU.inv ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o) ◁ (core0.hom ▷ (u1 ≫ m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1) ◁ (hV.hom ▷ (m4 ≫ g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (tLCr.hom ▷ (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2) ◁ (PAB.hom ▷ (a10 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (n1o ≫ n2o) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ n2o ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (n1o) ◁ (bnZ1.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (bnZ2.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
