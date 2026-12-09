import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Pasting lemmas for the associativity of `Ξ` with one full turn attached (bare bicategory): the upper side

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/XiSyllepsisPastingTop`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof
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

/-- **Pasting, upper side** (bare bicategory; generated calc chain, `gen/gen_level2.py`): the upper route of the associativity square of `Ξ` (`Xi`, `ep1⁻¹`, `pr⁻¹`, `Ph`), opened by `bn⁻¹`, `pr`, `et⁻¹` and closed by `et1⁻¹`, `bn`, `nu`, is the composite `Xi`, `ep`, `Ph`, `nu`. Moves: `et1⁻¹` is exchanged back to `ep1⁻¹` and cancels it (triangle identity `tri1`); `Xi` is exchanged to the front; `et⁻¹` becomes `ep` (triangle identity `triA`); `pr`, `pr⁻¹` and `bn⁻¹`, `bn` meet after exchanges and cancel. -/
theorem xiAssocSyllepsis_pasting_top {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y1 y2 y3 y4 : C}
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
    {k2 : x9 ⟶ x10}
    {p1a : x0 ⟶ y1}
    {p1b : y1 ⟶ x4}
    {lp2 : y1 ⟶ y2}
    {lp3 : y2 ⟶ y3}
    {bAB : y3 ⟶ y4}
    {aCD : y4 ⟶ x8}
    (Xi : bA ≫ aa ≫ bBC ≅ p1a ≫ p1b ≫ e)
    (ep : e ≫ a2 ≅ 𝟙 x4)
    (et : 𝟙 x3 ≅ a2 ≫ e)
    (ep1 : e1 ≫ a1 ≅ 𝟙 x3)
    (et1 : 𝟙 x7 ≅ a1 ≫ e1)
    (pr : u ≫ v ≫ w ≅ e ≫ e1)
    (bn : w ≫ b2 ≅ bt ≫ kc)
    (Ph : p1b ≫ u ≫ v ≅ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c)
    (nu : c ≫ bt ≅ 𝟙 x8)
    (tri1 : (𝟙 (e1) ⊗≫ ep1.inv ▷ (e1) ⊗≫ (e1) ◁ et1.inv ⊗≫ 𝟙 (e1) : e1 ⟶ e1) = 𝟙 (e1))
    (triA : (𝟙 (e ≫ a2 ≫ e) ⊗≫ (e) ◁ et.inv ⊗≫ 𝟙 (e) : e ≫ a2 ≫ e ⟶ e) = 𝟙 (e ≫ a2 ≫ e) ⊗≫ ep.hom ▷ (e) ⊗≫ 𝟙 (e)) :
    (𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (ep1.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (a1 ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ a1 ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c ≫ w) ◁ (et1.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) : bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2 ⟶ p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) =
      𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (bt ≫ kc ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by
  calc 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (ep1.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (a1 ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ a1 ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c ≫ w) ◁ (et1.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2)
      = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (ep1.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (a1 ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (p1a) ◁ (((Ph.hom ▷ (w)) ▷ (a1 ≫ e1) ≫ ((lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ≫ w) ◁ et1.inv) ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (ep1.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (a1 ≫ e1 ≫ b2 ≫ k2)) ⊗≫ (p1a) ◁ ((((p1b ≫ u ≫ v) ≫ w) ◁ et1.inv ≫ (Ph.hom ▷ (w)) ▷ (𝟙 x7)) ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [← whisker_exchange (Ph.hom ▷ (w)) et1.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (ep1.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ ((pr.inv ▷ (a1 ≫ e1) ≫ (u ≫ v ≫ w) ◁ et1.inv) ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (ep1.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (((e ≫ e1) ◁ et1.inv ≫ pr.inv ▷ (𝟙 x7)) ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [← whisker_exchange pr.inv et1.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ ((𝟙 (e1) ⊗≫ ep1.inv ▷ (e1) ⊗≫ (e1) ◁ et1.inv ⊗≫ 𝟙 (e1)) ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (bA ≫ aa ≫ bBC) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ Xi.hom ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ ((𝟙 (e1)) ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [tri1]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ ((bA ≫ aa ≫ bBC) ◁ et.inv ≫ Xi.hom ▷ (𝟙 x3)) ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (Xi.hom ▷ (a2 ≫ e) ≫ (p1a ≫ p1b ≫ e) ◁ et.inv) ▷ (e1 ≫ b2 ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange Xi.hom et.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (((bA ≫ aa ≫ bBC) ≫ a2) ◁ pr.hom ≫ (Xi.hom ▷ (a2)) ▷ (e ≫ e1)) ▷ (b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ ((Xi.hom ▷ (a2)) ▷ (u ≫ v ≫ w) ≫ ((p1a ≫ p1b ≫ e) ≫ a2) ◁ pr.hom) ▷ (b2 ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange (Xi.hom ▷ (a2)) pr.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (((bA ≫ aa ≫ bBC) ≫ a2 ≫ u ≫ v) ◁ bn.inv ≫ (Xi.hom ▷ (a2 ≫ u ≫ v)) ▷ (w ≫ b2)) ▷ (k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ ((Xi.hom ▷ (a2 ≫ u ≫ v)) ▷ (bt ≫ kc) ≫ ((p1a ≫ p1b ≫ e) ≫ a2 ≫ u ≫ v) ◁ bn.inv) ▷ (k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b ≫ e) ◁ (et.inv ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange (Xi.hom ▷ (a2 ≫ u ≫ v)) bn.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ ((𝟙 (e ≫ a2 ≫ e) ⊗≫ (e) ◁ et.inv ⊗≫ 𝟙 (e)) ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2) ◁ (pr.hom ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ ((𝟙 (e ≫ a2 ≫ e) ⊗≫ ep.hom ▷ (e) ⊗≫ 𝟙 (e)) ▷ (e1 ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [triA]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (p1a ≫ p1b) ◁ (((e ≫ a2) ◁ pr.hom ≫ ep.hom ▷ (e ≫ e1)) ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (p1a ≫ p1b) ◁ ((ep.hom ▷ (u ≫ v ≫ w) ≫ (𝟙 x4) ◁ pr.hom) ▷ (b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ (pr.inv ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange ep.hom pr.hom]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ ((pr.hom ≫ pr.inv) ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b ≫ e ≫ a2 ≫ u ≫ v) ◁ (bn.inv ▷ (k2)) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ p1b) ◁ ((𝟙 (u ≫ v ≫ w)) ▷ (b2 ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ ((((e ≫ a2) ≫ u ≫ v) ◁ bn.inv ≫ (ep.hom ▷ (u ≫ v)) ▷ (w ≫ b2)) ▷ (k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (((ep.hom ▷ (u ≫ v)) ▷ (bt ≫ kc) ≫ ((𝟙 x4) ≫ u ≫ v) ◁ bn.inv) ▷ (k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (w ≫ b2 ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange (ep.hom ▷ (u ≫ v)) bn.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ (((p1b ≫ u ≫ v) ◁ bn.inv ≫ Ph.hom ▷ (w ≫ b2)) ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ ((Ph.hom ▷ (bt ≫ kc) ≫ (lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ bn.inv) ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ (bn.hom ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [whisker_exchange Ph.hom bn.inv]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (bt ≫ kc ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ ((bn.inv ≫ bn.hom) ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (bt ≫ kc ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ c) ◁ ((𝟙 (bt ≫ kc)) ▷ (k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (bA ≫ aa ≫ bBC ≫ a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ Xi.hom ▷ (a2 ≫ u ≫ v ≫ bt ≫ kc ≫ k2) ⊗≫ (p1a ≫ p1b) ◁ (ep.hom ▷ (u ≫ v ≫ bt ≫ kc ≫ k2)) ⊗≫ (p1a) ◁ (Ph.hom ▷ (bt ≫ kc ≫ k2)) ⊗≫ (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD) ◁ (nu.hom ▷ (kc ≫ k2)) ⊗≫ 𝟙 (p1a ≫ lp2 ≫ lp3 ≫ bAB ≫ aCD ≫ kc ≫ k2) := by bicategory

end Pasting

end BraidedMonoidalBicategory

end Cattrace
