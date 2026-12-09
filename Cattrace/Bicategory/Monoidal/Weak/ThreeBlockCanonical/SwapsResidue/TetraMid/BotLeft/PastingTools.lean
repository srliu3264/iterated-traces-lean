import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The residue (Σ), middle tetrahedron T3, region BL: five tools of the pasting chain (bare bicategory)

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BL, part `TetraMid/BotLeft/PastingTools`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto,
proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the
monoidal symmetry map"). The statements are the agent's.

Five lemmas in a bare bicategory `C` (free letters, free isomorphisms between words, the facts used as hypotheses) that turn landed
facts into the forms in which the pasting chain of region BL (`swapsResidue_tetraMid_bot_left`, `TetraMid/BotLeft`) uses them: each
moves cells of an identity to its other side by cancelling them against their inverses. The proofs are `calc` chains of `whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_bot_left.py`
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

/-- **The composition axiom of `b`, inverted** (bare bicategory). Letters: `vr = (g ≫ h) ⊗ U`, `wr = U ⊗ (g ≫ h)` for a two-letter word, `bnRho`, `bnD`, `bnC` the pseudonaturality cells of `b` at `g ≫ h`, `g`, `h`, `tRCr`, `tLCr` the tensorators. `hS`: the composition axiom. Then the inverse cell at `g ≫ h` followed by the inverse tensorator is the inverse tensorator behind the braiding followed by the inverse cells at `g` and at `h`. -/
theorem swapsResidueTetraMidBotLeft_split_inv {o5 o6 o15 o14 o16 o17 : C}
    {a5 : o5 ⟶ o6}
    {c4 : o15 ⟶ o14}
    {c5 : o5 ⟶ o15}
    {vr : o5 ⟶ o14}
    {wr : o6 ⟶ o16}
    {gm : o14 ⟶ o16}
    {gm0 : o15 ⟶ o17}
    {m4 : o17 ⟶ o16}
    {u2i : o6 ⟶ o17}
    (bnRho : vr ≫ gm ≅ a5 ≫ wr)
    (tRCr : c5 ≫ c4 ≅ vr)
    (tLCr : u2i ≫ m4 ≅ wr)
    (bnD : c5 ≫ gm0 ≅ a5 ≫ u2i)
    (bnC : c4 ≫ gm ≅ gm0 ≫ m4)
    (hS : (𝟙 (vr ≫ gm) ⊗≫ bnRho.hom ⊗≫ 𝟙 (a5 ≫ wr) : vr ≫ gm ⟶ a5 ≫ wr) = 𝟙 (vr ≫ gm) ⊗≫ tRCr.inv ▷ (gm) ⊗≫ (c5) ◁ bnC.hom ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ 𝟙 (a5 ≫ wr)) :
    (𝟙 (a5 ≫ wr) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) : a5 ≫ wr ⟶ c5 ≫ c4 ≫ gm) =
      𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by
  have hLeft : (𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ bnRho.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) : a5 ≫ wr ⟶ c5 ≫ c4 ≫ gm) =
      𝟙 (a5 ≫ wr) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by
    calc 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ bnRho.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm)
        = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ (𝟙 (vr ≫ gm) ⊗≫ bnRho.hom ⊗≫ 𝟙 (a5 ≫ wr)) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ (𝟙 (vr ≫ gm) ⊗≫ tRCr.inv ▷ (gm) ⊗≫ (c5) ◁ bnC.hom ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ 𝟙 (a5 ≫ wr)) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [hS]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ (tRCr.hom ≫ tRCr.inv) ▷ (gm) ⊗≫ (c5) ◁ bnC.hom ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ (𝟙 (c5 ≫ c4)) ▷ (gm) ⊗≫ (c5) ◁ bnC.hom ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ (bnC.inv ≫ bnC.hom) ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ (𝟙 (gm0 ≫ m4)) ⊗≫ bnD.hom ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ (bnD.inv ≫ bnD.hom) ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ (𝟙 (a5 ≫ u2i)) ▷ (m4) ⊗≫ (a5) ◁ tLCr.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ (tLCr.inv ≫ tLCr.hom) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ (𝟙 (wr)) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
  have hRight : (𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ bnRho.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) : a5 ≫ wr ⟶ c5 ≫ c4 ≫ gm) =
      𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by
    calc 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ bnRho.hom ⊗≫ bnRho.inv ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm)
        = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ (bnRho.hom ≫ bnRho.inv) ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ tRCr.hom ▷ (gm) ⊗≫ (𝟙 (vr ≫ gm)) ⊗≫ tRCr.inv ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ (tRCr.hom ≫ tRCr.inv) ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ (𝟙 (c5 ≫ c4)) ▷ (gm) ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (a5 ≫ wr) ⊗≫ (a5) ◁ tLCr.inv ⊗≫ bnD.inv ▷ (m4) ⊗≫ (c5) ◁ bnC.inv ⊗≫ 𝟙 (c5 ≫ c4 ≫ gm) := by bicategory
  exact hLeft.symm.trans hRight

/-- **A triangle identity as an insertion** (bare bicategory). Letters: `u1i`, `u1` an equivalence and its inverse, `hU` the unit, `eU` the counit. `hTri`: the triangle identity at `u1i`. Then inserting `u1 ≫ u1i` behind `u1i` by the unit is inserting `u1i ≫ u1` in front of it by the inverse counit. -/
theorem swapsResidueTetraMidBotLeft_zigzag_insert {o27 o17 : C}
    {u1 : o27 ⟶ o17}
    {u1i : o17 ⟶ o27}
    (hU : 𝟙 o27 ≅ u1 ≫ u1i)
    (eU : u1i ≫ u1 ≅ 𝟙 o17)
    (hTri : (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ 𝟙 (u1i) : u1i ⟶ u1i) = 𝟙 (u1i)) :
    (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) : u1i ⟶ u1i ≫ u1 ≫ u1i) =
      𝟙 (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by
  have hLeft : (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) : u1i ⟶ u1i ≫ u1 ≫ u1i) =
      𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by
    calc 𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i)
        = 𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ (eU.hom ≫ eU.inv) ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by bicategory
      _ = 𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ (𝟙 (u1i ≫ u1)) ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by bicategory
  have hRight : (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) : u1i ⟶ u1i ≫ u1 ≫ u1i) =
      𝟙 (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by
    calc 𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i)
        = 𝟙 (u1i) ⊗≫ (𝟙 (u1i) ⊗≫ (u1i) ◁ hU.hom ⊗≫ eU.hom ▷ (u1i) ⊗≫ 𝟙 (u1i)) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by bicategory
      _ = 𝟙 (u1i) ⊗≫ (𝟙 (u1i)) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by rw [hTri]
      _ = 𝟙 (u1i) ⊗≫ eU.inv ▷ (u1i) ⊗≫ 𝟙 (u1i ≫ u1 ≫ u1i) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The modification axiom of the unit of `a`, as an exchange** (bare bicategory). Letters: `p1o = (U ⊗ U) ⊗ f`, `hN`, `hQ` the units of `a` at the source and at the target of `f`, `asN2`, `aNy` the pseudonaturality cells of `a` and of `a•` at `(U, U, f)`. `hE`: the modification axiom. Then the unit at the source followed by the inverse cell of `a•` is the unit at the target followed by the cell of `a`. -/
theorem swapsResidueTetraMidBotLeft_unit_modif {o1 o25 o33 o35 : C}
    {n1o : o1 ⟶ o25}
    {n1oi : o25 ⟶ o1}
    {z1 : o25 ⟶ o33}
    {p1o : o1 ⟶ o35}
    {q0 : o33 ⟶ o35}
    {nQ : o35 ⟶ o33}
    (hN : 𝟙 o1 ≅ n1o ≫ n1oi)
    (aNy : z1 ≫ q0 ≅ n1oi ≫ p1o)
    (hQ : 𝟙 o35 ≅ nQ ≫ q0)
    (asN2 : p1o ≫ nQ ≅ n1o ≫ z1)
    (hE : (𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ 𝟙 (n1o ≫ n1oi ≫ p1o) : p1o ⟶ n1o ≫ n1oi ≫ p1o) = 𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ 𝟙 (n1o ≫ n1oi ≫ p1o)) :
    (𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) : p1o ⟶ n1o ≫ z1 ≫ q0) =
      𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by
  have hLeft : (𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) : p1o ⟶ n1o ≫ z1 ≫ q0) =
      𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by
    calc 𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0)
        = 𝟙 (p1o) ⊗≫ (𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ 𝟙 (n1o ≫ n1oi ≫ p1o)) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by bicategory
      _ = 𝟙 (p1o) ⊗≫ (𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ 𝟙 (n1o ≫ n1oi ≫ p1o)) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by rw [hE]
      _ = 𝟙 (p1o) ⊗≫ hN.hom ▷ (p1o) ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by bicategory
  have hRight : (𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) : p1o ⟶ n1o ≫ z1 ≫ q0) =
      𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by
    calc 𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ aNy.hom ⊗≫ (n1o) ◁ aNy.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0)
        = 𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ (aNy.hom ≫ aNy.inv) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by bicategory
      _ = 𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ (n1o) ◁ (𝟙 (z1 ≫ q0)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (p1o) ⊗≫ (p1o) ◁ hQ.hom ⊗≫ asN2.hom ▷ (q0) ⊗≫ 𝟙 (n1o ≫ z1 ≫ q0) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The slot transport of the core with its last cell on the other side** (bare bicategory). Letters as in the statement of `cyclicShiftXiSyllepsisLCore_transport` (`SwapsResidue.TetraLeft.CoreTransport`), whose conclusion is `hTr`; the cell `bnZ1` (the pseudonaturality cell of `b` that carries the 1-cell to the right again) is moved to the right side as its inverse. -/
theorem swapsResidueTetraMidBotLeft_transport_shift {o1 o2 o15 o17 o18 o19 o25 o27 o31 o33 o35 o36 : C}
    {a1 : o1 ⟶ o2}
    {c3o : o2 ⟶ o15}
    {gm0 : o15 ⟶ o17}
    {gm2 : o18 ⟶ o19}
    {n1o : o1 ⟶ o25}
    {n1oi : o25 ⟶ o1}
    {n2o : o25 ⟶ o27}
    {u1i : o17 ⟶ o27}
    {y1 : o27 ⟶ o31}
    {z1 : o25 ⟶ o33}
    {z2 : o33 ⟶ o31}
    {p1 : o1 ⟶ o35}
    {p1o : o1 ⟶ o35}
    {p2 : o2 ⟶ o36}
    {p2o : o2 ⟶ o36}
    {p4 : o17 ⟶ o19}
    {p5 : o15 ⟶ o18}
    {b2 : o35 ⟶ o36}
    {q0 : o33 ⟶ o35}
    {nQ : o35 ⟶ o33}
    {q1 : o19 ⟶ o31}
    {q3 : o36 ⟶ o18}
    (bnC2 : p5 ≫ gm2 ≅ gm0 ≫ p4)
    (aNf2 : p2o ≫ q3 ≅ c3o ≫ p5)
    (tIRf2 : p2o ≅ p2)
    (bnF2 : p1 ≫ b2 ≅ a1 ≫ p2)
    (hQ : 𝟙 o35 ≅ nQ ≫ q0)
    (coreR : q0 ≫ b2 ≫ q3 ≫ gm2 ≫ q1 ≅ z2)
    (tILf2 : p1o ≅ p1)
    (asN2 : p1o ≫ nQ ≅ n1o ≫ z1)
    (bnZ1 : z1 ≫ z2 ≅ n2o ≫ y1)
    (aNz2 : p4 ≫ q1 ≅ u1i ≫ y1)
    (hN : 𝟙 o1 ≅ n1o ≫ n1oi)
    (core0 : n1oi ≫ a1 ≫ c3o ≫ gm0 ≫ u1i ≅ n2o)
    (hTr : (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ 𝟙 (n1o ≫ n2o ≫ y1) : a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1 ⟶ n1o ≫ n2o ≫ y1) = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz2.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ y1) ⊗≫ (n1o) ◁ (core0.hom ▷ (y1)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ y1)) :
    (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) : a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1 ⟶ n1o ≫ z1 ≫ z2) =
      𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz2.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ y1) ⊗≫ (n1o) ◁ (core0.hom ▷ (y1)) ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by
  have hLeft : (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) : a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1 ⟶ n1o ≫ z1 ≫ z2) =
      𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by
    calc 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2)
        = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ (bnZ1.hom ≫ bnZ1.inv) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by bicategory
      _ = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ (𝟙 (z1 ≫ z2)) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by bicategory
  have hRight : (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) : a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1 ⟶ n1o ≫ z1 ≫ z2) =
      𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz2.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ y1) ⊗≫ (n1o) ◁ (core0.hom ▷ (y1)) ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by
    calc 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2)
        = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o) ◁ (bnC2.inv ▷ (q1)) ⊗≫ (a1) ◁ (aNf2.inv ▷ (gm2 ≫ q1)) ⊗≫ (a1) ◁ (tIRf2.hom ▷ (q3 ≫ gm2 ≫ q1)) ⊗≫ bnF2.inv ▷ (q3 ≫ gm2 ≫ q1) ⊗≫ (p1) ◁ (hQ.hom ▷ (b2 ≫ q3 ≫ gm2 ≫ q1)) ⊗≫ (p1 ≫ nQ) ◁ coreR.hom ⊗≫ tILf2.inv ▷ (nQ ≫ z2) ⊗≫ asN2.hom ▷ (z2) ⊗≫ (n1o) ◁ bnZ1.hom ⊗≫ 𝟙 (n1o ≫ n2o ≫ y1)) ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by bicategory
      _ = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz2.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ y1) ⊗≫ (n1o) ◁ (core0.hom ▷ (y1)) ⊗≫ 𝟙 (n1o ≫ n2o ≫ y1)) ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by rw [hTr]
      _ = 𝟙 (a1 ≫ c3o ≫ gm0 ≫ p4 ≫ q1) ⊗≫ (a1 ≫ c3o ≫ gm0) ◁ aNz2.hom ⊗≫ hN.hom ▷ (a1 ≫ c3o ≫ gm0 ≫ u1i ≫ y1) ⊗≫ (n1o) ◁ (core0.hom ▷ (y1)) ⊗≫ (n1o) ◁ bnZ1.inv ⊗≫ 𝟙 (n1o ≫ z1 ≫ z2) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The cell of `b` at an inverse equivalence, inverted** (bare bicategory). Letters: `z3 ≫ z3i` with counit `eY` in front of the braidings, `y2i ≫ y2` with unit `hW` behind them, `bnZ2`, `bnH` the pseudonaturality cells of `b` at the inverse equivalence and at the equivalence. `hM`: the cell at the inverse is the mate of the cell at the equivalence. Then the inverse cell at the inverse is: the inverse counit, the cell at the equivalence, the inverse unit. -/
theorem swapsResidueTetraMidBotLeft_mate_inv {o31 o32 o33 o34 : C}
    {y2 : o31 ⟶ o32}
    {y2i : o32 ⟶ o31}
    {z2 : o33 ⟶ o31}
    {z3 : o33 ⟶ o34}
    {z3i : o34 ⟶ o33}
    {z4 : o34 ⟶ o32}
    (bnZ2 : z3 ≫ z4 ≅ z2 ≫ y2)
    (eY : z3 ≫ z3i ≅ 𝟙 o33)
    (bnH : z3i ≫ z2 ≅ z4 ≫ y2i)
    (hW : 𝟙 o32 ≅ y2i ≫ y2)
    (hM : (𝟙 (z3 ≫ z4) ⊗≫ bnZ2.hom ⊗≫ 𝟙 (z2 ≫ y2) : z3 ≫ z4 ⟶ z2 ≫ y2) = 𝟙 (z3 ≫ z4) ⊗≫ (z3 ≫ z4) ◁ hW.hom ⊗≫ (z3) ◁ (bnH.inv ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ 𝟙 (z2 ≫ y2)) :
    (𝟙 (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) : z2 ≫ y2 ⟶ z3 ≫ z4) =
      𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ 𝟙 (z3 ≫ z4) := by
  have hLeft : (𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ bnZ2.hom ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) : z2 ≫ y2 ⟶ z3 ≫ z4) =
      𝟙 (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by
    calc 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ bnZ2.hom ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4)
        = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ (𝟙 (z3 ≫ z4) ⊗≫ bnZ2.hom ⊗≫ 𝟙 (z2 ≫ y2)) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ (𝟙 (z3 ≫ z4) ⊗≫ (z3 ≫ z4) ◁ hW.hom ⊗≫ (z3) ◁ (bnH.inv ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ 𝟙 (z2 ≫ y2)) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by rw [hM]
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ (hW.inv ≫ hW.hom) ⊗≫ (z3) ◁ (bnH.inv ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ (𝟙 (y2i ≫ y2)) ⊗≫ (z3) ◁ (bnH.inv ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ ((bnH.hom ≫ bnH.inv) ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ ((𝟙 (z3i ≫ z2)) ▷ (y2)) ⊗≫ eY.hom ▷ (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (z2 ≫ y2) ⊗≫ (eY.inv ≫ eY.hom) ▷ (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
      _ = 𝟙 (z2 ≫ y2) ⊗≫ (𝟙 (𝟙 o33)) ▷ (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (z2 ≫ y2) ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
  have hRight : (𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ bnZ2.hom ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4) : z2 ≫ y2 ⟶ z3 ≫ z4) =
      𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ 𝟙 (z3 ≫ z4) := by
    calc 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ bnZ2.hom ⊗≫ bnZ2.inv ⊗≫ 𝟙 (z3 ≫ z4)
        = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ (bnZ2.hom ≫ bnZ2.inv) ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ (𝟙 (z3 ≫ z4)) ⊗≫ 𝟙 (z3 ≫ z4) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (z2 ≫ y2) ⊗≫ eY.inv ▷ (z2 ≫ y2) ⊗≫ (z3) ◁ (bnH.hom ▷ (y2)) ⊗≫ (z3 ≫ z4) ◁ hW.inv ⊗≫ 𝟙 (z3 ≫ z4) := by bicategory
  exact hLeft.symm.trans hRight

end Pasting

end BraidedMonoidalBicategory

end Cattrace
