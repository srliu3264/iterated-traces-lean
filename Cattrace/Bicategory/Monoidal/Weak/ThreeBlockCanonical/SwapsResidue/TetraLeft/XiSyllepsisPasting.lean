import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisPastingMid
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraLeft.XiSyllepsisPastingTop

/-!
# Pasting lemmas for the associativity of `Ξ` with one full turn attached (bare bicategory): the unit detour and the assembly

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/XiSyllepsisPasting`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof
of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the
monoidal symmetry map"). The statements are the agent's.

Pasting lemmas in a bare bicategory `C`: the 1-cells are free letters, the 2-cells free isomorphisms between words, the facts used
are hypotheses. In `TetraLeft/XiSyllepsisAssoc` the letters are instantiated (`bA = b_{A,(B⊗C)⊗D}`, `aa = a_{B⊗C,D,A}`, `bBC = b_{B⊗C,D⊗A}`,
`a2 = a_{D,A,B⊗C}`, `e = a•_{D,A,B⊗C}`, `u = U_D ⊗ a•_{A,B,C}`, `v = a•_{D,A⊗B,C}`, `w = a•_{D,A,B} ⊗ U_C`, `a1 = a_{D⊗A,B,C}`, `e1 = a•_{D⊗A,B,C}`,
`bt = b_{D⊗(A⊗B),C}`, `c = b_{C,D⊗(A⊗B)}`, `kc = U_C ⊗ a•_{D,A,B}`, `b2 = b_{(D⊗A)⊗B,C}`, `bC = b_{C,(D⊗A)⊗B}`, `k2 = a•_{C,D⊗A,B}`, `aC = a_{C,D⊗A,B}`, …;
`Xi = Ξ_{D,A,B⊗C}`, `ep`/`et` the counit/unit of `a` at `(D,A,B⊗C)`, `ep1`/`et1` at `(D⊗A,B,C)`, `pr = pentRev D A B C`, `bn = b_{(a•_{D,A,B},U_C)}`,
`Ph` = (`b_{(a•_{A,B,C},U_D)}⁻¹`, the unit of `a` at `(A⊗B,C,D)`, `Ξ⁻¹_{D,A⊗B,C}`), `nu = ν_{C,D⊗(A⊗B)}`, `etg` the unit of `a` at `(B,C,D⊗A)`,
`xi = Ξ⁻¹_{D⊗A,B,C}`, `nup = ν_{C,(D⊗A)⊗B}`, `etC` the unit of `a` at `(C,D⊗A,B)`, `ps` = (`pentagonator B C D A⁻¹`, two pseudonaturality cells
of `b`, `Ξ_{C⊗D,A,B}`), `pc = pentagonCell A B C D⁻¹`, `p2 = pentVar₂ C D A B⁻¹`, `bnp = b_{(U_C,a•_{D,A,B})}`). The proofs are `calc` chains of
`whisker_exchange` moves written by the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_level2.py` (every move: `bicategory` to a
focused form of the composite, then one `rw`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, the unit detour** (bare bicategory; generated calc chain): in the lower route with the core of brick G, the inverse unit `etC⁻¹` and the unit `etC` meet after two exchanges and cancel. -/
theorem xiAssocSyllepsis_pasting_bot {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y1 y2 y3 y4 z1 w1 w2 : C}
    {bA : x0 ⟶ x1}
    {aa : x1 ⟶ x2}
    {bBC : x2 ⟶ x3}
    {a2 : x3 ⟶ x4}
    {e : x4 ⟶ x3}
    {u : x4 ⟶ x5}
    {v : x5 ⟶ x6}
    {w : x6 ⟶ x7}
    {e1 : x3 ⟶ x7}
    {bt : x6 ⟶ x8}
    {kc : x8 ⟶ x9}
    {b2 : x7 ⟶ x9}
    {bC : x9 ⟶ x7}
    {k2 : x9 ⟶ x10}
    {aC : x10 ⟶ x9}
    {p1a : x0 ⟶ y1}
    {lp2 : y1 ⟶ y2}
    {lp3 : y2 ⟶ y3}
    {bAB : y3 ⟶ y4}
    {aCD : y4 ⟶ x8}
    {g : x2 ⟶ z1}
    {gi : z1 ⟶ x2}
    {bB : z1 ⟶ x10}
    {l1 : x0 ⟶ w1}
    {l2 : w1 ⟶ y3}
    {r1 : y4 ⟶ w2}
    {r2 : w2 ⟶ x10}
    (et : 𝟙 x3 ≅ a2 ≫ e)
    (pr : u ≫ v ≫ w ≅ e ≫ e1)
    (bn : w ≫ b2 ≅ bt ≫ kc)
    (etg : 𝟙 x2 ≅ g ≫ gi)
    (xi : gi ≫ bBC ≫ e1 ≅ bB ≫ aC ≫ bC)
    (nup : bC ≫ b2 ≅ 𝟙 x9)
    (etC : 𝟙 x10 ≅ aC ≫ k2)
    (ps : bA ≫ aa ≫ g ≫ bB ≅ l1 ≫ l2 ≫ bAB ≫ r1 ≫ r2)
    (pc : l1 ≫ l2 ≅ p1a ≫ lp2 ≫ lp3)
    (p2 : r1 ≫ r2 ≫ aC ≅ aCD ≫ kc) :
    (𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB) ◁ etC.inv ⊗≫ ps.hom ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) : bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2 ⟶ p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) =
      𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ps.hom ▷ (aC ≫ k2) ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2 ≫ aC ≫ k2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by
  calc 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB) ◁ etC.inv ⊗≫ ps.hom ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2)
      = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ((bA ≫ aa ≫ g ≫ bB) ◁ etC.inv ≫ ps.hom ▷ (𝟙 x10)) ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ (ps.hom ▷ (aC ≫ k2) ≫ (l1 ≫ l2 ≫ bAB ≫ r1 ≫ r2) ◁ etC.inv) ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange ps.hom etC.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ps.hom ▷ (aC ≫ k2) ⊗≫ (((l1 ≫ l2) ≫ bAB ≫ r1 ≫ r2) ◁ etC.inv ≫ (pc.hom ▷ (bAB ≫ r1 ≫ r2)) ▷ (𝟙 x10)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ps.hom ▷ (aC ≫ k2) ⊗≫ ((pc.hom ▷ (bAB ≫ r1 ≫ r2)) ▷ (aC ≫ k2) ≫ ((p1a ≫ lp2 ≫ lp3) ≫ bAB ≫ r1 ≫ r2) ◁ etC.inv) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange (pc.hom ▷ (bAB ≫ r1 ≫ r2)) etC.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ps.hom ▷ (aC ≫ k2) ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2 ≫ aC ≫ k2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ (etC.inv ≫ etC.hom) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ps.hom ▷ (aC ≫ k2) ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2 ≫ aC ≫ k2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ (𝟙 (aC ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ ps.hom ▷ (aC ≫ k2) ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2 ≫ aC ≫ k2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory

/-- **Pasting** (bare bicategory): from the associativity square `hT`, the two triangle identities `tri1`, `triA` and the
modification axiom `hnu`, the composite `Xi`, `ep`, `Ph`, `nu` is the composite `bn⁻¹`, `pr`, `et⁻¹`, `etg`, `xi`, `nup`, `etC⁻¹`, `ps`,
`pc`, `etC`, `p2`. -/
theorem xiAssocSyllepsis_pasting {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y1 y2 y3 y4 z1 w1 w2 : C}
    {bA : x0 ⟶ x1}
    {aa : x1 ⟶ x2}
    {bBC : x2 ⟶ x3}
    {a2 : x3 ⟶ x4}
    {e : x4 ⟶ x3}
    {u : x4 ⟶ x5}
    {v : x5 ⟶ x6}
    {w : x6 ⟶ x7}
    {a1 : x7 ⟶ x3}
    {e1 : x3 ⟶ x7}
    {bt : x6 ⟶ x8}
    {c : x8 ⟶ x6}
    {kc : x8 ⟶ x9}
    {b2 : x7 ⟶ x9}
    {bC : x9 ⟶ x7}
    {k2 : x9 ⟶ x10}
    {aC : x10 ⟶ x9}
    {p1a : x0 ⟶ y1}
    {p1b : y1 ⟶ x4}
    {lp2 : y1 ⟶ y2}
    {lp3 : y2 ⟶ y3}
    {bAB : y3 ⟶ y4}
    {aCD : y4 ⟶ x8}
    {g : x2 ⟶ z1}
    {gi : z1 ⟶ x2}
    {bB : z1 ⟶ x10}
    {l1 : x0 ⟶ w1}
    {l2 : w1 ⟶ y3}
    {r1 : y4 ⟶ w2}
    {r2 : w2 ⟶ x10}
    (Xi : bA ≫ aa ≫ bBC ≅ p1a ≫ p1b ≫ e)
    (ep : e ≫ a2 ≅ 𝟙 x4)
    (et : 𝟙 x3 ≅ a2 ≫ e)
    (ep1 : e1 ≫ a1 ≅ 𝟙 x3)
    (et1 : 𝟙 x7 ≅ a1 ≫ e1)
    (pr : u ≫ v ≫ w ≅ e ≫ e1)
    (bn : w ≫ b2 ≅ bt ≫ kc)
    (Ph : p1b ≫ u ≫ v ≅ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c)
    (nu : c ≫ bt ≅ 𝟙 x8)
    (etg : 𝟙 x2 ≅ g ≫ gi)
    (xi : gi ≫ bBC ≫ e1 ≅ bB ≫ aC ≫ bC)
    (nup : bC ≫ b2 ≅ 𝟙 x9)
    (etC : 𝟙 x10 ≅ aC ≫ k2)
    (ps : bA ≫ aa ≫ g ≫ bB ≅ l1 ≫ l2 ≫ bAB ≫ r1 ≫ r2)
    (pc : l1 ≫ l2 ≅ p1a ≫ lp2 ≫ lp3)
    (p2 : r1 ≫ r2 ≫ aC ≅ aCD ≫ kc)
    (bnp : kc ≫ bC ≅ c ≫ w)
    (hT : (𝟙 (bA ≫ aa ≫ bBC) ⊗≫ Xi.hom ⊗≫ (p1a ≫ p1b ≫ e) ◁ ep1.inv ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (a1)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ a1)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c ≫ w ≫ a1) : bA ≫ aa ≫ bBC ⟶ p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c ≫ w ≫ a1) = 𝟙 (bA ≫ aa ≫ bBC) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC)) ⊗≫ (bA ≫ aa ≫ g ≫ gi ≫ bBC) ◁ ep1.inv ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (a1)) ⊗≫ ps.hom ▷ (aC ≫ bC ≫ a1) ⊗≫ (l1 ≫ l2 ≫ bAB) ◁ (p2.hom ▷ (bC ≫ a1)) ⊗≫ (l1 ≫ l2 ≫ bAB ≫ aCD) ◁ (bnp.hom ▷ (a1)) ⊗≫ pc.hom ▷ (bAB ≫ aCD ≫ c ≫ w ≫ a1) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c ≫ w ≫ a1))
    (tri1 : (𝟙 (e1) ⊗≫ ep1.inv ▷ (e1) ⊗≫ (e1) ◁ et1.inv ⊗≫ 𝟙 (e1) : e1 ⟶ e1) = 𝟙 (e1))
    (triA : (𝟙 (e ≫ a2 ≫ e) ⊗≫ (e) ◁ et.inv ⊗≫ 𝟙 (e) : e ≫ a2 ≫ e ⟶ e) = 𝟙 (e ≫ a2 ≫ e) ⊗≫ ep.hom ▷ (e) ⊗≫ 𝟙 (e))
    (hnu : (𝟙 (kc ≫ bC ≫ b2) ⊗≫ bnp.hom ▷ (b2) ⊗≫ (c) ◁ bn.hom ⊗≫ nu.hom ▷ (kc) ⊗≫ 𝟙 (kc) : kc ≫ bC ≫ b2 ⟶ kc) = 𝟙 (kc ≫ bC ≫ b2) ⊗≫ (kc) ◁ nup.hom ⊗≫ 𝟙 (kc)) :
    (𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (bt ≫ kc ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) : bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2 ⟶ p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) =
      𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa) ◁ (etg.hom ▷ (bBC ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g) ◁ (xi.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB ≫ aC) ◁ (nup.hom ▷ (k2)) ⊗≫ (bA ≫ aa ≫ g ≫ bB) ◁ etC.inv ⊗≫ ps.hom ⊗≫ pc.hom ▷ (bAB ≫ r1 ≫ r2) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ r1 ≫ r2) ◁ etC.hom ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB) ◁ (p2.hom ▷ (k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) :=
  (xiAssocSyllepsis_pasting_top Xi ep et ep1 et1 pr bn Ph nu tri1 triA).symm.trans
    ((xiAssocSyllepsis_pasting_mid Xi et ep1 et1 pr bn Ph nu etg xi nup ps pc p2 bnp hT tri1 hnu).trans
      (xiAssocSyllepsis_pasting_bot et pr bn etg xi nup etC ps pc p2).symm)

end Pasting

end BraidedMonoidalBicategory

end Cattrace
