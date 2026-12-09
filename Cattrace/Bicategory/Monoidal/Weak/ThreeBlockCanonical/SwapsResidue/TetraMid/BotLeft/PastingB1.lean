import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The residue (Σ), middle tetrahedron T3, region BL: the pasting chain, segment B1 (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BL, part `TetraMid/BotLeft/PastingB1`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto,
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

/-- **Pasting, region BL of the middle tetrahedron: the right side, segment 1** (bare bicategory; generated calc chain, `gen/gen_bot_left.py` of G2 hand t1). Letters and cells as in the module docstring; a path of 21 cells is brought to one of 20 cells by 4 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hSplit2`, `hEta2`). -/
theorem swapsResidueTetraMidBotLeft_pasting_b1 {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o15 o17 o18 o19 o25 o27 o28 o29 o30 o31 o32 o33 o34 o35 o36 : C}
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
    {gm0 : o15 ⟶ o17}
    {gm2 : o18 ⟶ o19}
    {n1o : o1 ⟶ o25}
    {n1oi : o25 ⟶ o1}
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
    (bnPhi : a9 ≫ a10 ≅ x1 ≫ x2)
    (eV : u2i ≫ u2 ≅ 𝟙 o6)
    (eU : u1i ≫ u1 ≅ 𝟙 o17)
    (Mid : u1 ≫ u2 ≫ a6 ≫ a7 ≫ a8 ≅ y1 ≫ y2 ≫ y3 ≫ y4)
    (bnG : y4 ≫ x1 ≅ x1p ≫ y4p)
    (aNz2 : p4 ≫ q1 ≅ u1i ≫ y1)
    (tLCs : u2i ≫ p4 ≅ ws)
    (bnSig : vs ≫ gm2 ≅ a5 ≫ ws)
    (tRCs : c5 ≫ p5 ≅ vs)
    (pR : a3 ≫ a4 ≫ c5 ≅ c1 ≫ c3o)
    (hB : 𝟙 o2 ≅ a2 ≫ c1)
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
    (bnC2 : p5 ≫ gm2 ≅ gm0 ≫ p4)
    (hQ : 𝟙 o35 ≅ nQ ≫ q0)
    (asN2 : p1o ≫ nQ ≅ n1o ≫ z1)
    (hSplit2 : (𝟙 (a5 ≫ ws) ⊗≫ bnSig.inv ⊗≫ tRCs.inv ▷ (gm2) ⊗≫ 𝟙 (c5 ≫ p5 ≫ gm2) : a5 ≫ ws ⟶ c5 ≫ p5 ≫ gm2) = 𝟙 (a5 ≫ ws) ⊗≫ (a5) ◁ tLCs.inv ⊗≫ bnD.inv ▷ (p4) ⊗≫ (c5) ◁ bnC2.inv ⊗≫ 𝟙 (c5 ≫ p5 ≫ gm2))
    (hEta2 : (𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) : p1o ⟶ n1o ≫ z1 ≫ q0) = 𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0)) :
    (𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCs.hom ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnSig.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (tRCs.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) : a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11 ⟶ n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) =
      𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (p1o) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ asN2.hom ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by
  calc 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCs.hom ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnSig.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (tRCs.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)
      = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCs.hom ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ ((𝟙 (a5 ≫ ws) ⊗≫ bnSig.inv ⊗≫ tRCs.inv ▷ (gm2) ⊗≫ 𝟙 (c5 ≫ p5 ≫ gm2)) ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (tLCs.hom ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ ((𝟙 (a5 ≫ ws) ⊗≫ (a5) ◁ tLCs.inv ⊗≫ bnD.inv ▷ (p4) ⊗≫ (c5) ◁ bnC2.inv ⊗≫ 𝟙 (c5 ≫ p5 ≫ gm2)) ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [hSplit2]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ ((tLCs.hom ≫ tLCs.inv) ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ c5) ◁ (bnC2.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ ((𝟙 (u2i ≫ p4)) ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ c5) ◁ (bnC2.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ hN.hom ▷ (p1o ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o) ◁ (aNy.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ c5) ◁ (bnC2.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0)) ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ c5) ◁ (bnC2.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ p5 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0)) ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [hEta2]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (((a2 ≫ a3 ≫ a4 ≫ c5) ◁ bnC2.inv ≫ (𝟙 (a2 ≫ a3 ≫ a4 ≫ c5) ⊗≫ (a2) ◁ pR.hom ⊗≫ hB.inv ▷ (c3o) ⊗≫ 𝟙 (c3o) : a2 ≫ a3 ≫ a4 ≫ c5 ⟶ c3o) ▷ (p5 ≫ gm2)) ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (p1o) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ asN2.hom ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (((𝟙 (a2 ≫ a3 ≫ a4 ≫ c5) ⊗≫ (a2) ◁ pR.hom ⊗≫ hB.inv ▷ (c3o) ⊗≫ 𝟙 (c3o) : a2 ≫ a3 ≫ a4 ≫ c5 ⟶ c3o) ▷ (gm0 ≫ p4) ≫ (c3o) ◁ bnC2.inv) ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (p1o) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ asN2.hom ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by rw [whisker_exchange (𝟙 (a2 ≫ a3 ≫ a4 ≫ c5) ⊗≫ (a2) ◁ pR.hom ⊗≫ hB.inv ▷ (c3o) ⊗≫ 𝟙 (c3o) : a2 ≫ a3 ≫ a4 ≫ c5 ⟶ c3o) bnC2.inv]
    _ = 𝟙 (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8 ≫ a9 ≫ a10 ≫ a11) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ a6 ≫ a7 ≫ a8) ◁ (bnPhi.hom ▷ (a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5) ◁ (eV.inv ▷ (a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (eU.inv ▷ (u2 ≫ a6 ≫ a7 ≫ a8 ≫ x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i) ◁ (Mid.hom ▷ (x1 ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i ≫ u1i ≫ y1 ≫ y2 ≫ y3) ◁ (bnG.hom ▷ (x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4 ≫ a5 ≫ u2i) ◁ (aNz2.inv ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2 ≫ a3 ≫ a4) ◁ (bnD.inv ▷ (p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ a2) ◁ (pR.hom ▷ (gm0 ≫ p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (hB.inv ▷ (c3o ≫ gm0 ≫ p4 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ tILf2.inv ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (p1o) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ asN2.hom ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) ⊗≫ (n1o ≫ z1) ◁ (eY.inv ▷ (q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≫ y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z3i) ◁ (coreR.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3) ◁ (bnH.hom ▷ (y2 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ (n1o ≫ z1 ≫ z3 ≫ z4) ◁ (hW.inv ▷ (y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z3 ≫ z4 ≫ y3 ≫ x1p ≫ y4p ≫ x2 ≫ a11) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
