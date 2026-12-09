import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The bridge (B): the Eckmann–Hilton symmetry read through a scalar box, abstract form

Thirteen theorems over an ARBITRARY bicategory, Mathlib only, proved, no `sorry` (proved by SHEAF G2 hand t1 for G4, 2026-12-02;
the calc chains of the pasting are generated). No tensor product, no unit object, no braiding in the statements: one letter per
cell, every fact of the monoidal bicategory a hypothesis in its landed form.

**Letters.** `u : j ⟶ i` the unitor through which the scalar is read, `u'` its adjoint inverse, `η`, `ε` their unit and counit;
`l' : i ⟶ j`, `r : j ⟶ i` the stacking's own `L•_I`, `R_I`; `s`, `w : i ⟶ i` the scalar and the strand; `S`, `W : j ⟶ j` the scalar and
the strand in their tensor slots, `T` the two stacked. The box is `u' ⊙ S ⊙ u`, with unit cell `bu : u' ⊙ S ⊙ u ≅ s`; `n`, `n'` are the
naturality cells of `u`, `u'` at the strand, `x : S ⊙ W ≅ W ⊙ S` the interchange, `ρs`, `ρw` the stacking's unit cells at the scalar
and at the strand, `θ : r ⊙ l' ≅ 𝟙` its contraction, `σ₁`, `σ₂` the two merges into `T`, and `a : u' ≅ l'`, `b : u ≅ r` the comparison
of the two frames.

**`scalarBox_symmetry_bridge`.** Given the triangle identities of `(η, ε)` (`htl`, `htr`), the mate relation between `n` and `n'`
(`hη`), the unit cells of the box and of the strand through the comparison (`hu`, `hw`), the contraction through the comparison
(`hθ`) and `x ; σ₂ = σ₁` (`hx`): the eight cells of stack / unstack — `ρs⁻¹`, `ρw⁻¹`, `θ`, `σ₁`, `σ₂⁻¹`, `θ⁻¹`, `ρs`, `ρw` — and the five
cells of the centrality of the box — `bu⁻¹`, `n⁻¹`, `x`, `n'⁻¹`, `bu` — are the same 2-cell `s ⊙ w ⟹ w ⊙ s`. In words: the symmetry of
the endomorphisms of the unit, read as stack / unstack, is the centrality of the scalar box between its unit cells. The other
twelve theorems are its parts (`…_scalar_in`, `…_scalar_out`, `…_strand_in`, `…_strand_out`, `…_theta_inv`, `…_zigzag_inv`, `…_mate`,
`…_merge`, the three segments `…_pasting_c1`–`c3` and `…_pasting`).

**The two readings**, made by later modules of G4's direct route for the weak big square: `u` the LEFT unitor of the unit object
(the scalar in the first tensor slot, the strand in the second) and `u` the RIGHT unitor (the slots exchanged); in both the two
ends of each side are matched with the concrete cells by unfolding and `bicategory`.

**Source.** No document states it in this form; the symmetry of the endomorphisms of the unit of a monoidal bicategory is the
Eckmann–Hilton argument, and this module is its bookkeeping in letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section Pasting

/-! ### The pasting on abstract letters (generated calc chains: every move is `bicategory` to a focused form of the composite, then one `rw`;
generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_bridge.py`). Letters: `up`, `lp` stand for `u'`, `l'`; `eta`, `eps`,
`np`, `rs`, `rw`, `th`, `s1`, `s2` for `η`, `ε`, `n'`, `ρs`, `ρw`, `θ`, `σ₁`, `σ₂`. A PATH is a composite of whiskered cells on a word of 1-cells. -/

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The stacking's unit at the scalar, inverted, is the inverse unit cell of the box and the comparison of the frames** (from `hu`). -/
theorem scalarBox_symmetry_bridge_scalar_in {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {s : o2 ⟶ o2}
    {S : o1 ⟶ o1}
    (bu : up ≫ S ≫ u ≅ s)
    (rs : lp ≫ S ≫ r ≅ s)
    (a : up ≅ lp)
    (b : u ≅ r)
    (hu : (𝟙 (up ≫ S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) : up ≫ S ≫ u ⟶ s) = 𝟙 (up ≫ S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s)) :
    (𝟙 (s) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) : s ⟶ lp ≫ S ≫ r) =
      𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ 𝟙 (lp ≫ S ≫ r) := by
  have hLeft : (𝟙 (s) ⊗≫ bu.inv ⊗≫ bu.hom ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) : s ⟶ lp ≫ S ≫ r) =
      𝟙 (s) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) := by
    calc 𝟙 (s) ⊗≫ bu.inv ⊗≫ bu.hom ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r)
        = 𝟙 (s) ⊗≫ (bu.inv ≫ bu.hom) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) := by bicategory
      _ = 𝟙 (s) ⊗≫ (𝟙 (s)) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (s) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) := by bicategory
  have hRight : (𝟙 (s) ⊗≫ bu.inv ⊗≫ bu.hom ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) : s ⟶ lp ≫ S ≫ r) =
      𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ 𝟙 (lp ≫ S ≫ r) := by
    calc 𝟙 (s) ⊗≫ bu.inv ⊗≫ bu.hom ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r)
        = 𝟙 (s) ⊗≫ bu.inv ⊗≫ (𝟙 (up ≫ S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s)) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) := by bicategory
      _ = 𝟙 (s) ⊗≫ bu.inv ⊗≫ (𝟙 (up ≫ S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s)) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) := by rw [hu]
      _ = 𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ (rs.hom ≫ rs.inv) ⊗≫ 𝟙 (lp ≫ S ≫ r) := by bicategory
      _ = 𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ (𝟙 (lp ≫ S ≫ r)) ⊗≫ 𝟙 (lp ≫ S ≫ r) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ 𝟙 (lp ≫ S ≫ r) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The stacking's unit at the scalar is the comparison inverted and the unit cell of the box** (from `hu`). -/
theorem scalarBox_symmetry_bridge_scalar_out {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {s : o2 ⟶ o2}
    {S : o1 ⟶ o1}
    (bu : up ≫ S ≫ u ≅ s)
    (rs : lp ≫ S ≫ r ≅ s)
    (a : up ≅ lp)
    (b : u ≅ r)
    (hur : (𝟙 (up ≫ S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s) : up ≫ S ≫ u ⟶ s) = 𝟙 (up ≫ S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s)) :
    (𝟙 (lp ≫ S ≫ r) ⊗≫ rs.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s) =
      𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) := by
  have hLeft : (𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s) =
      𝟙 (lp ≫ S ≫ r) ⊗≫ rs.hom ⊗≫ 𝟙 (s) := by
    calc 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s)
        = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ (a.inv ≫ a.hom) ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s) := by bicategory
      _ = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ (𝟙 (lp)) ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ (b.inv ≫ b.hom) ⊗≫ rs.hom ⊗≫ 𝟙 (s) := by bicategory
      _ = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ (𝟙 (r)) ⊗≫ rs.hom ⊗≫ 𝟙 (s) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (lp ≫ S ≫ r) ⊗≫ rs.hom ⊗≫ 𝟙 (s) := by bicategory
  have hRight : (𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s) =
      𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) := by
    calc 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s)
        = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ (𝟙 (up ≫ S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s)) ⊗≫ 𝟙 (s) := by bicategory
      _ = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ (𝟙 (up ≫ S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s)) ⊗≫ 𝟙 (s) := by rw [hur]
      _ = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The stacking's unit at the strand, inverted, is the inverse counit, the inverse naturality cell of `u` and the comparison** (from `hw`). -/
theorem scalarBox_symmetry_bridge_strand_in {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {w : o2 ⟶ o2}
    {W : o1 ⟶ o1}
    (eps : up ≫ u ≅ 𝟙 o2)
    (n : W ≫ u ≅ u ≫ w)
    (rw : lp ≫ W ≫ r ≅ w)
    (a : up ≅ lp)
    (b : u ≅ r)
    (hw : (𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) : up ≫ W ≫ u ⟶ w) = 𝟙 (up ≫ W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w)) :
    (𝟙 (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r) =
      𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r) := by
  have hLeft : (𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r) =
      𝟙 (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by
    calc 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r)
        = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ (n.inv ≫ n.hom) ⊗≫ eps.hom ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by bicategory
      _ = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ (𝟙 (u ≫ w)) ⊗≫ eps.hom ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (w) ⊗≫ (eps.inv ≫ eps.hom) ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by bicategory
      _ = 𝟙 (w) ⊗≫ (𝟙 (𝟙 o2)) ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by bicategory
  have hRight : (𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r) =
      𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r) := by
    calc 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r)
        = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ (𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w)) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by bicategory
      _ = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ (𝟙 (up ≫ W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w)) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) := by rw [hw]
      _ = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ (rw.hom ≫ rw.inv) ⊗≫ 𝟙 (lp ≫ W ≫ r) := by bicategory
      _ = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ (𝟙 (lp ≫ W ≫ r)) ⊗≫ 𝟙 (lp ≫ W ≫ r) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The stacking's unit at the strand is the comparison inverted, the naturality cell of `u` and the counit** (from `hw`). -/
theorem scalarBox_symmetry_bridge_strand_out {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {w : o2 ⟶ o2}
    {W : o1 ⟶ o1}
    (eps : up ≫ u ≅ 𝟙 o2)
    (n : W ≫ u ≅ u ≫ w)
    (rw : lp ≫ W ≫ r ≅ w)
    (a : up ≅ lp)
    (b : u ≅ r)
    (hwr : (𝟙 (up ≫ W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w) : up ≫ W ≫ u ⟶ w) = 𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w)) :
    (𝟙 (lp ≫ W ≫ r) ⊗≫ rw.hom ⊗≫ 𝟙 (w) : lp ≫ W ≫ r ⟶ w) =
      𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) := by
  have hLeft : (𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w) : lp ≫ W ≫ r ⟶ w) =
      𝟙 (lp ≫ W ≫ r) ⊗≫ rw.hom ⊗≫ 𝟙 (w) := by
    calc 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w)
        = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ (a.inv ≫ a.hom) ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w) := by bicategory
      _ = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ (𝟙 (lp)) ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ (b.inv ≫ b.hom) ⊗≫ rw.hom ⊗≫ 𝟙 (w) := by bicategory
      _ = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ (𝟙 (r)) ⊗≫ rw.hom ⊗≫ 𝟙 (w) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (lp ≫ W ≫ r) ⊗≫ rw.hom ⊗≫ 𝟙 (w) := by bicategory
  have hRight : (𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w) : lp ≫ W ≫ r ⟶ w) =
      𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) := by
    calc 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w)
        = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (𝟙 (up ≫ W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w)) ⊗≫ 𝟙 (w) := by bicategory
      _ = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w)) ⊗≫ 𝟙 (w) := by rw [hwr]
      _ = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The contraction, inverted behind the strand, is the unit and the comparison** (from `hth`). -/
theorem scalarBox_symmetry_bridge_theta_inv {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {W : o1 ⟶ o1}
    (eta : 𝟙 o1 ≅ u ≫ up)
    (th : r ≫ lp ≅ 𝟙 o1)
    (a : up ≅ lp)
    (b : u ≅ r)
    (hthr : (𝟙 (r ≫ lp) ⊗≫ b.inv ▷ (lp) ⊗≫ (u) ◁ a.inv ⊗≫ eta.inv ⊗≫ 𝟙 (𝟙 o1) : r ≫ lp ⟶ 𝟙 o1) = 𝟙 (r ≫ lp) ⊗≫ th.hom ⊗≫ 𝟙 (𝟙 o1)) :
    (𝟙 (W) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) : W ⟶ W ≫ r ≫ lp) =
      𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ 𝟙 (W ≫ r ≫ lp) := by
  have hLeft : (𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (b.inv ▷ (lp)) ⊗≫ (W ≫ u) ◁ a.inv ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) : W ⟶ W ≫ r ≫ lp) =
      𝟙 (W) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by
    calc 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (b.inv ▷ (lp)) ⊗≫ (W ≫ u) ◁ a.inv ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp)
        = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ ((b.hom ≫ b.inv) ▷ (lp)) ⊗≫ (W ≫ u) ◁ a.inv ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ ((𝟙 (u)) ▷ (lp)) ⊗≫ (W ≫ u) ◁ a.inv ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ (a.hom ≫ a.inv) ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ (𝟙 (up)) ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (W) ⊗≫ (W) ◁ (eta.hom ≫ eta.inv) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
      _ = 𝟙 (W) ⊗≫ (W) ◁ (𝟙 (𝟙 o1)) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (W) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
  have hRight : (𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (b.inv ▷ (lp)) ⊗≫ (W ≫ u) ◁ a.inv ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) : W ⟶ W ≫ r ≫ lp) =
      𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ 𝟙 (W ≫ r ≫ lp) := by
    calc 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (b.inv ▷ (lp)) ⊗≫ (W ≫ u) ◁ a.inv ⊗≫ (W) ◁ eta.inv ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp)
        = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (𝟙 (r ≫ lp) ⊗≫ b.inv ▷ (lp) ⊗≫ (u) ◁ a.inv ⊗≫ eta.inv ⊗≫ 𝟙 (𝟙 o1)) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (𝟙 (r ≫ lp) ⊗≫ th.hom ⊗≫ 𝟙 (𝟙 o1)) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) := by rw [hthr]
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (th.hom ≫ th.inv) ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ (W) ◁ (𝟙 (r ≫ lp)) ⊗≫ 𝟙 (W ≫ r ≫ lp) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ 𝟙 (W ≫ r ≫ lp) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The left triangle, inverted**: the inverse counit behind `u`, then the inverse unit in front, is the identity (from `htl`). -/
theorem scalarBox_symmetry_bridge_zigzag_inv {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    (eta : 𝟙 o1 ≅ u ≫ up)
    (eps : up ≫ u ≅ 𝟙 o2)
    (htl : (𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ 𝟙 (u) : u ⟶ u) = 𝟙 (u)) :
    (𝟙 (u) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) : u ⟶ u) =
      𝟙 (u) := by
  have hLeft : (𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) : u ⟶ u) =
      𝟙 (u) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) := by
    calc 𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u)
        = 𝟙 (u) ⊗≫ (𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ 𝟙 (u)) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) := by bicategory
      _ = 𝟙 (u) ⊗≫ (𝟙 (u)) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) := by rw [htl]
      _ = 𝟙 (u) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) := by bicategory
  have hRight : (𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) : u ⟶ u) =
      𝟙 (u) := by
    calc 𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u)
        = 𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ (eps.hom ≫ eps.inv) ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) := by bicategory
      _ = 𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ (𝟙 (up ≫ u)) ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (u) ⊗≫ (eta.hom ≫ eta.inv) ▷ (u) ⊗≫ 𝟙 (u) := by bicategory
      _ = 𝟙 (u) ⊗≫ (𝟙 (𝟙 o1)) ▷ (u) ⊗≫ 𝟙 (u) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (u) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The mate**: the unit behind the strand, the naturality cell of `u`, the counit — the inverse naturality cell of `u'` (from the modification axiom `heta` of the unit and the right triangle `htr`). -/
theorem scalarBox_symmetry_bridge_mate {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {w : o2 ⟶ o2}
    {W : o1 ⟶ o1}
    (eta : 𝟙 o1 ≅ u ≫ up)
    (eps : up ≫ u ≅ 𝟙 o2)
    (n : W ≫ u ≅ u ≫ w)
    (np : w ≫ up ≅ up ≫ W)
    (heta : (𝟙 (W) ⊗≫ eta.hom ▷ (W) ⊗≫ (u) ◁ np.inv ⊗≫ 𝟙 (u ≫ w ≫ up) : W ⟶ u ≫ w ≫ up) = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ n.hom ▷ (up) ⊗≫ 𝟙 (u ≫ w ≫ up))
    (htr : (𝟙 (up) ⊗≫ (up) ◁ eta.hom ⊗≫ eps.hom ▷ (up) ⊗≫ 𝟙 (up) : up ⟶ up) = 𝟙 (up)) :
    (𝟙 (up ≫ W) ⊗≫ (up ≫ W) ◁ eta.hom ⊗≫ (up) ◁ (n.hom ▷ (up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) : up ≫ W ⟶ w ≫ up) =
      𝟙 (up ≫ W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up) := by
  have hLeft : (𝟙 (up ≫ W) ⊗≫ (up) ◁ (eta.hom ▷ (W)) ⊗≫ (up ≫ u) ◁ np.inv ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) : up ≫ W ⟶ w ≫ up) =
      𝟙 (up ≫ W) ⊗≫ (up ≫ W) ◁ eta.hom ⊗≫ (up) ◁ (n.hom ▷ (up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) := by
    calc 𝟙 (up ≫ W) ⊗≫ (up) ◁ (eta.hom ▷ (W)) ⊗≫ (up ≫ u) ◁ np.inv ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up)
        = 𝟙 (up ≫ W) ⊗≫ (up) ◁ (𝟙 (W) ⊗≫ eta.hom ▷ (W) ⊗≫ (u) ◁ np.inv ⊗≫ 𝟙 (u ≫ w ≫ up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) := by bicategory
      _ = 𝟙 (up ≫ W) ⊗≫ (up) ◁ (𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ n.hom ▷ (up) ⊗≫ 𝟙 (u ≫ w ≫ up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) := by rw [heta]
      _ = 𝟙 (up ≫ W) ⊗≫ (up ≫ W) ◁ eta.hom ⊗≫ (up) ◁ (n.hom ▷ (up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) := by bicategory
  have hRight : (𝟙 (up ≫ W) ⊗≫ (up) ◁ (eta.hom ▷ (W)) ⊗≫ (up ≫ u) ◁ np.inv ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) : up ≫ W ⟶ w ≫ up) =
      𝟙 (up ≫ W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up) := by
    calc 𝟙 (up ≫ W) ⊗≫ (up) ◁ (eta.hom ▷ (W)) ⊗≫ (up ≫ u) ◁ np.inv ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up)
        = 𝟙 (up ≫ W) ⊗≫ (up) ◁ (eta.hom ▷ (W)) ⊗≫ ((up ≫ u) ◁ np.inv ≫ eps.hom ▷ (w ≫ up)) ⊗≫ 𝟙 (w ≫ up) := by bicategory
      _ = 𝟙 (up ≫ W) ⊗≫ (up) ◁ (eta.hom ▷ (W)) ⊗≫ (eps.hom ▷ (up ≫ W) ≫ (𝟙 o2) ◁ np.inv) ⊗≫ 𝟙 (w ≫ up) := by rw [whisker_exchange eps.hom np.inv]
      _ = 𝟙 (up ≫ W) ⊗≫ (𝟙 (up) ⊗≫ (up) ◁ eta.hom ⊗≫ eps.hom ▷ (up) ⊗≫ 𝟙 (up)) ▷ (W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up) := by bicategory
      _ = 𝟙 (up ≫ W) ⊗≫ (𝟙 (up)) ▷ (W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up) := by rw [htr]
      _ = 𝟙 (up ≫ W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up) := by bicategory
  exact hLeft.symm.trans hRight

/-- **The first merge against the second is the interchange** (from `hx`). -/
theorem scalarBox_symmetry_bridge_merge {o1 : C}
    {S : o1 ⟶ o1}
    {W : o1 ⟶ o1}
    {T : o1 ⟶ o1}
    (x : S ≫ W ≅ W ≫ S)
    (s1 : S ≫ W ≅ T)
    (s2 : W ≫ S ≅ T)
    (hx : (𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ 𝟙 (T) : S ≫ W ⟶ T) = 𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ 𝟙 (T)) :
    (𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) : S ≫ W ⟶ W ≫ S) =
      𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ 𝟙 (W ≫ S) := by
  have hLeft : (𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) : S ≫ W ⟶ W ≫ S) =
      𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) := by
    calc 𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S)
        = 𝟙 (S ≫ W) ⊗≫ (𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ 𝟙 (T)) ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) := by bicategory
      _ = 𝟙 (S ≫ W) ⊗≫ (𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ 𝟙 (T)) ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) := by rw [hx]
      _ = 𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) := by bicategory
  have hRight : (𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) : S ≫ W ⟶ W ≫ S) =
      𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ 𝟙 (W ≫ S) := by
    calc 𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S)
        = 𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ (s2.hom ≫ s2.inv) ⊗≫ 𝟙 (W ≫ S) := by bicategory
      _ = 𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ (𝟙 (W ≫ S)) ⊗≫ 𝟙 (W ≫ S) := by rw [Iso.hom_inv_id]
      _ = 𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ 𝟙 (W ≫ S) := by bicategory
  exact hLeft.symm.trans hRight

/-- **Pasting, the bridge (B): stack / unstack, segment 1** (bare bicategory; generated calc chain). Letters and cells as in the module docstring; a path of 8 cells is brought to one of 11 cells by 8 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hF1`, `hF2`, `hth`). -/
theorem scalarBox_symmetry_bridge_pasting_c1 {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {s : o2 ⟶ o2}
    {w : o2 ⟶ o2}
    {S : o1 ⟶ o1}
    {W : o1 ⟶ o1}
    {T : o1 ⟶ o1}
    (rs : lp ≫ S ≫ r ≅ s)
    (rw : lp ≫ W ≫ r ≅ w)
    (th : r ≫ lp ≅ 𝟙 o1)
    (s1 : S ≫ W ≅ T)
    (s2 : W ≫ S ≅ T)
    (bu : up ≫ S ≫ u ≅ s)
    (a : up ≅ lp)
    (eps : up ≫ u ≅ 𝟙 o2)
    (eta : 𝟙 o1 ≅ u ≫ up)
    (n : W ≫ u ≅ u ≫ w)
    (b : u ≅ r)
    (hF1 : (𝟙 (s) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r) : s ⟶ lp ≫ S ≫ r) = 𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ 𝟙 (lp ≫ S ≫ r))
    (hF2 : (𝟙 (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r) = 𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r))
    (hth : (𝟙 (r ≫ lp) ⊗≫ th.hom ⊗≫ 𝟙 (𝟙 o1) : r ≫ lp ⟶ 𝟙 o1) = 𝟙 (r ≫ lp) ⊗≫ b.inv ▷ (lp) ⊗≫ (u) ◁ a.inv ⊗≫ eta.inv ⊗≫ 𝟙 (𝟙 o1)) :
    (𝟙 (s ≫ w) ⊗≫ rs.inv ▷ (w) ⊗≫ (lp ≫ S ≫ r) ◁ rw.inv ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) : s ≫ w ⟶ w ≫ s) =
      𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (u ≫ w)) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by
  calc 𝟙 (s ≫ w) ⊗≫ rs.inv ▷ (w) ⊗≫ (lp ≫ S ≫ r) ◁ rw.inv ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s)
      = 𝟙 (s ≫ w) ⊗≫ (𝟙 (s) ⊗≫ rs.inv ⊗≫ 𝟙 (lp ≫ S ≫ r)) ▷ (w) ⊗≫ (lp ≫ S ≫ r) ◁ rw.inv ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ (𝟙 (s) ⊗≫ bu.inv ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ 𝟙 (lp ≫ S ≫ r)) ▷ (w) ⊗≫ (lp ≫ S ≫ r) ◁ rw.inv ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF1]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ (b.hom ▷ (w)) ⊗≫ (lp ≫ S ≫ r) ◁ (𝟙 (w) ⊗≫ rw.inv ⊗≫ 𝟙 (lp ≫ W ≫ r)) ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ (b.hom ▷ (w)) ⊗≫ (lp ≫ S ≫ r) ◁ (𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r)) ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF2]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ (b.hom ▷ (w)) ⊗≫ (lp ≫ S ≫ r) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ r ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ r) ◁ (a.hom ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ r ≫ lp ≫ W) ◁ b.hom ⊗≫ (lp ≫ S) ◁ ((𝟙 (r ≫ lp) ⊗≫ th.hom ⊗≫ 𝟙 (𝟙 o1)) ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ (b.hom ▷ (w)) ⊗≫ (lp ≫ S ≫ r) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ r ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ r) ◁ (a.hom ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ r ≫ lp ≫ W) ◁ b.hom ⊗≫ (lp ≫ S) ◁ ((𝟙 (r ≫ lp) ⊗≫ b.inv ▷ (lp) ⊗≫ (u) ◁ a.inv ⊗≫ eta.inv ⊗≫ 𝟙 (𝟙 o1)) ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hth]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ (b.hom ▷ (w)) ⊗≫ (lp ≫ S) ◁ ((r) ◁ (𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r) ≫ b.inv ▷ (lp ≫ W ≫ r)) ⊗≫ (lp ≫ S ≫ u) ◁ (a.inv ▷ (W ≫ r)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ (b.hom ▷ (w)) ⊗≫ (lp ≫ S) ◁ (b.inv ▷ (w) ≫ (u) ◁ (𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r)) ⊗≫ (lp ≫ S ≫ u) ◁ (a.inv ▷ (W ≫ r)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange b.inv (𝟙 (w) ⊗≫ eps.inv ▷ (w) ⊗≫ (up) ◁ n.inv ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ 𝟙 (lp ≫ W ≫ r) : w ⟶ lp ≫ W ≫ r)]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ ((b.hom ≫ b.inv) ▷ (w)) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ u ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ u) ◁ (a.hom ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ u ≫ lp ≫ W) ◁ b.hom ⊗≫ (lp ≫ S ≫ u) ◁ (a.inv ▷ (W ≫ r)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ ((𝟙 (u)) ▷ (w)) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ u ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ u) ◁ (a.hom ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ u ≫ lp ≫ W) ◁ b.hom ⊗≫ (lp ≫ S ≫ u) ◁ (a.inv ▷ (W ≫ r)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ u ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ u) ◁ (a.hom ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ u) ◁ (((lp) ≫ W) ◁ b.hom ≫ (a.inv ▷ (W)) ▷ (r)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ u ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ u) ◁ (a.hom ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ u) ◁ ((a.inv ▷ (W)) ▷ (u) ≫ ((up) ≫ W) ◁ b.hom) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange (a.inv ▷ (W)) b.hom]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ u ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ u) ◁ ((a.hom ≫ a.inv) ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ u ≫ up ≫ W) ◁ b.hom ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S ≫ u ≫ up) ◁ n.inv ⊗≫ (lp ≫ S ≫ u) ◁ ((𝟙 (up)) ▷ (W ≫ u)) ⊗≫ (lp ≫ S ≫ u ≫ up ≫ W) ◁ b.hom ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S) ◁ ((u ≫ up) ◁ (𝟙 (u ≫ w) ⊗≫ n.inv ⊗≫ (W) ◁ b.hom ⊗≫ 𝟙 (W ≫ r) : u ≫ w ⟶ W ≫ r) ≫ eta.inv ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (u ≫ w) ≫ (𝟙 o1) ◁ (𝟙 (u ≫ w) ⊗≫ n.inv ⊗≫ (W) ◁ b.hom ⊗≫ 𝟙 (W ≫ r) : u ≫ w ⟶ W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange eta.inv (𝟙 (u ≫ w) ⊗≫ n.inv ⊗≫ (W) ◁ b.hom ⊗≫ 𝟙 (W ≫ r) : u ≫ w ⟶ W ≫ r)]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (u ≫ w)) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory

/-- **Pasting, the bridge (B): stack / unstack, segment 2** (bare bicategory; generated calc chain). Letters and cells as in the module docstring; a path of 11 cells is brought to one of 12 cells by 8 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hF1p`, `hF2p`, `hF3p`, `hF4`). -/
theorem scalarBox_symmetry_bridge_pasting_c2 {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {s : o2 ⟶ o2}
    {w : o2 ⟶ o2}
    {S : o1 ⟶ o1}
    {W : o1 ⟶ o1}
    {T : o1 ⟶ o1}
    (bu : up ≫ S ≫ u ≅ s)
    (a : up ≅ lp)
    (eps : up ≫ u ≅ 𝟙 o2)
    (eta : 𝟙 o1 ≅ u ≫ up)
    (n : W ≫ u ≅ u ≫ w)
    (b : u ≅ r)
    (s1 : S ≫ W ≅ T)
    (s2 : W ≫ S ≅ T)
    (th : r ≫ lp ≅ 𝟙 o1)
    (rs : lp ≫ S ≫ r ≅ s)
    (rw : lp ≫ W ≫ r ≅ w)
    (hF1p : (𝟙 (lp ≫ S ≫ r) ⊗≫ rs.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s) = 𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s))
    (hF2p : (𝟙 (lp ≫ W ≫ r) ⊗≫ rw.hom ⊗≫ 𝟙 (w) : lp ≫ W ≫ r ⟶ w) = 𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w))
    (hF3p : (𝟙 (W) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp) : W ⟶ W ≫ r ≫ lp) = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ 𝟙 (W ≫ r ≫ lp))
    (hF4 : (𝟙 (u) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u) : u ⟶ u) = 𝟙 (u)) :
    (𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (u ≫ w)) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) : s ≫ w ⟶ w ≫ s) =
      𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ up ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by
  calc 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S ≫ u) ◁ (eps.inv ▷ (w)) ⊗≫ (lp ≫ S) ◁ (eta.inv ▷ (u ≫ w)) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s)
      = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ ((𝟙 (u) ⊗≫ (u) ◁ eps.inv ⊗≫ eta.inv ▷ (u) ⊗≫ 𝟙 (u)) ▷ (w)) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ ((𝟙 (u)) ▷ (w)) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF4]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp) ◁ ((𝟙 (W) ⊗≫ (W) ◁ th.inv ⊗≫ 𝟙 (W ≫ r ≫ lp)) ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp) ◁ ((𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ (W ≫ u) ◁ a.hom ⊗≫ (W) ◁ (b.hom ▷ (lp)) ⊗≫ 𝟙 (W ≫ r ≫ lp)) ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF3p]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.hom ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ (𝟙 (lp ≫ S ≫ r) ⊗≫ rs.hom ⊗≫ 𝟙 (s)) ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.hom ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ (𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s)) ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF1p]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.hom ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W ≫ r ≫ lp ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ r) ◁ (a.inv ▷ (S ≫ u)) ⊗≫ (lp ≫ W ≫ r) ◁ bu.hom ⊗≫ (𝟙 (lp ≫ W ≫ r) ⊗≫ rw.hom ⊗≫ 𝟙 (w)) ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.hom ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W ≫ r ≫ lp ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ r) ◁ (a.inv ▷ (S ≫ u)) ⊗≫ (lp ≫ W ≫ r) ◁ bu.hom ⊗≫ (𝟙 (lp ≫ W ≫ r) ⊗≫ (lp ≫ W) ◁ b.inv ⊗≫ a.inv ▷ (W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w)) ▷ (s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF2p]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.hom ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W) ◁ ((r) ◁ (𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s) ≫ b.inv ▷ (s)) ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.hom ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W) ◁ (b.inv ▷ (lp ≫ S ≫ r) ≫ (u) ◁ (𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s)) ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange b.inv (𝟙 (lp ≫ S ≫ r) ⊗≫ (lp ≫ S) ◁ b.inv ⊗≫ a.inv ▷ (S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) : lp ≫ S ≫ r ⟶ s)]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ ((b.hom ≫ b.inv) ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ lp ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ (a.inv ▷ (S ≫ u)) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W) ◁ ((𝟙 (u)) ▷ (lp ≫ S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ lp ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ (a.inv ▷ (S ≫ u)) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (((lp) ≫ S) ◁ b.inv ≫ (a.inv ▷ (S)) ▷ (u)) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ (a.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ ((a.inv ▷ (S)) ▷ (r) ≫ ((up) ≫ S) ◁ b.inv) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange (a.inv ▷ (S)) b.inv]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ ((a.hom ≫ a.inv) ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ up ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u) ◁ ((𝟙 (up)) ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ up ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ up ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory

/-- **Pasting, the bridge (B): stack / unstack, segment 3** (bare bicategory; generated calc chain). Letters and cells as in the module docstring; a path of 12 cells is brought to one of 5 cells by 7 moves (`whisker_exchange`, cancellations of a cell against its inverse, the hypotheses `hF5`, `hF6`). -/
theorem scalarBox_symmetry_bridge_pasting_c3 {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {s : o2 ⟶ o2}
    {w : o2 ⟶ o2}
    {S : o1 ⟶ o1}
    {W : o1 ⟶ o1}
    {T : o1 ⟶ o1}
    (bu : up ≫ S ≫ u ≅ s)
    (a : up ≅ lp)
    (n : W ≫ u ≅ u ≫ w)
    (b : u ≅ r)
    (s1 : S ≫ W ≅ T)
    (s2 : W ≫ S ≅ T)
    (eta : 𝟙 o1 ≅ u ≫ up)
    (eps : up ≫ u ≅ 𝟙 o2)
    (x : S ≫ W ≅ W ≫ S)
    (np : w ≫ up ≅ up ≫ W)
    (hF5 : (𝟙 (up ≫ W) ⊗≫ (up ≫ W) ◁ eta.hom ⊗≫ (up) ◁ (n.hom ▷ (up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up) : up ≫ W ⟶ w ≫ up) = 𝟙 (up ≫ W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up))
    (hF6 : (𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S) : S ≫ W ⟶ W ≫ S) = 𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ 𝟙 (W ≫ S)) :
    (𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ up ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) : s ≫ w ⟶ w ≫ s) =
      𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ np.inv ▷ (S ≫ u) ⊗≫ (w) ◁ bu.hom ⊗≫ 𝟙 (w ≫ s) := by
  calc 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ u ≫ up ≫ S) ◁ b.inv ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s)
      = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ ((𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ (W) ◁ (eta.hom ▷ (S)) ⊗≫ 𝟙 (W ≫ u ≫ up ≫ S) : S ≫ W ⟶ W ≫ u ≫ up ≫ S) ▷ (r) ≫ (W ≫ u ≫ up ≫ S) ◁ b.inv) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ b.hom ⊗≫ (lp) ◁ ((S ≫ W) ◁ b.inv ≫ (𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ (W) ◁ (eta.hom ▷ (S)) ⊗≫ 𝟙 (W ≫ u ≫ up ≫ S) : S ≫ W ⟶ W ≫ u ≫ up ≫ S) ▷ (u)) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [← whisker_exchange (𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ (W) ◁ (eta.hom ▷ (S)) ⊗≫ 𝟙 (W ≫ u ≫ up ≫ S) : S ≫ W ⟶ W ≫ u ≫ up ≫ S) b.inv]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ (b.hom ≫ b.inv) ⊗≫ (lp) ◁ (s1.hom ▷ (u)) ⊗≫ (lp) ◁ (s2.inv ▷ (u)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (lp ≫ S) ◁ n.inv ⊗≫ (lp ≫ S ≫ W) ◁ (𝟙 (u)) ⊗≫ (lp) ◁ (s1.hom ▷ (u)) ⊗≫ (lp) ◁ (s2.inv ▷ (u)) ⊗≫ (lp ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (lp ≫ W ≫ u) ◁ bu.hom ⊗≫ a.inv ▷ (W ≫ u ≫ s) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ ((lp) ◁ (𝟙 (S ≫ u ≫ w) ⊗≫ (S) ◁ n.inv ⊗≫ s1.hom ▷ (u) ⊗≫ s2.inv ▷ (u) ⊗≫ (W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (W ≫ u) ◁ bu.hom ⊗≫ 𝟙 (W ≫ u ≫ s) : S ≫ u ≫ w ⟶ W ≫ u ≫ s) ≫ a.inv ▷ (W ≫ u ≫ s)) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ a.hom ▷ (S ≫ u ≫ w) ⊗≫ (a.inv ▷ (S ≫ u ≫ w) ≫ (up) ◁ (𝟙 (S ≫ u ≫ w) ⊗≫ (S) ◁ n.inv ⊗≫ s1.hom ▷ (u) ⊗≫ s2.inv ▷ (u) ⊗≫ (W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (W ≫ u) ◁ bu.hom ⊗≫ 𝟙 (W ≫ u ≫ s) : S ≫ u ≫ w ⟶ W ≫ u ≫ s)) ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange a.inv (𝟙 (S ≫ u ≫ w) ⊗≫ (S) ◁ n.inv ⊗≫ s1.hom ▷ (u) ⊗≫ s2.inv ▷ (u) ⊗≫ (W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (W ≫ u) ◁ bu.hom ⊗≫ 𝟙 (W ≫ u ≫ s) : S ≫ u ≫ w ⟶ W ≫ u ≫ s)]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (a.hom ≫ a.inv) ▷ (S ≫ u ≫ w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (s1.hom ▷ (u)) ⊗≫ (up) ◁ (s2.inv ▷ (u)) ⊗≫ (up ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (up ≫ W ≫ u) ◁ bu.hom ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (𝟙 (up)) ▷ (S ≫ u ≫ w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (s1.hom ▷ (u)) ⊗≫ (up) ◁ (s2.inv ▷ (u)) ⊗≫ (up ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (up ≫ W ≫ u) ◁ bu.hom ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ ((𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ s2.inv ⊗≫ 𝟙 (W ≫ S)) ▷ (u)) ⊗≫ (up ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (up ≫ W ≫ u) ◁ bu.hom ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ ((𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ 𝟙 (W ≫ S)) ▷ (u)) ⊗≫ (up ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ (up ≫ W ≫ u) ◁ bu.hom ⊗≫ (up) ◁ (n.hom ▷ (s)) ⊗≫ eps.hom ▷ (w ≫ s) ⊗≫ 𝟙 (w ≫ s) := by rw [hF6]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ (up ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ ((up ≫ W ≫ u) ◁ bu.hom ≫ (𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) : up ≫ W ≫ u ⟶ w) ▷ (s)) ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ (up ≫ W) ◁ (eta.hom ▷ (S ≫ u)) ⊗≫ ((𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) : up ≫ W ≫ u ⟶ w) ▷ (up ≫ S ≫ u) ≫ (w) ◁ bu.hom) ⊗≫ 𝟙 (w ≫ s) := by rw [whisker_exchange (𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) : up ≫ W ≫ u ⟶ w) bu.hom]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ (𝟙 (up ≫ W) ⊗≫ (up ≫ W) ◁ eta.hom ⊗≫ (up) ◁ (n.hom ▷ (up)) ⊗≫ eps.hom ▷ (w ≫ up) ⊗≫ 𝟙 (w ≫ up)) ▷ (S ≫ u) ⊗≫ (w) ◁ bu.hom ⊗≫ 𝟙 (w ≫ s) := by bicategory
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ (𝟙 (up ≫ W) ⊗≫ np.inv ⊗≫ 𝟙 (w ≫ up)) ▷ (S ≫ u) ⊗≫ (w) ◁ bu.hom ⊗≫ 𝟙 (w ≫ s) := by rw [hF5]
    _ = 𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ np.inv ▷ (S ≫ u) ⊗≫ (w) ◁ bu.hom ⊗≫ 𝟙 (w ≫ s) := by bicategory

/-- **The bridge (B) on paths** (bare bicategory): the eight cells of stack / unstack and the five cells of the centrality side are the same 2-cell `s ≫ w ⟶ w ≫ s`, the seven hypotheses of `scalarBox_symmetry_bridge` given as identities of paths. The tools above turn the hypotheses, then the segments of the chain are composed. -/
theorem scalarBox_symmetry_bridge_pasting {o1 o2 : C}
    {u : o1 ⟶ o2}
    {up : o2 ⟶ o1}
    {lp : o2 ⟶ o1}
    {r : o1 ⟶ o2}
    {s : o2 ⟶ o2}
    {w : o2 ⟶ o2}
    {S : o1 ⟶ o1}
    {W : o1 ⟶ o1}
    {T : o1 ⟶ o1}
    (eta : 𝟙 o1 ≅ u ≫ up)
    (eps : up ≫ u ≅ 𝟙 o2)
    (bu : up ≫ S ≫ u ≅ s)
    (n : W ≫ u ≅ u ≫ w)
    (np : w ≫ up ≅ up ≫ W)
    (x : S ≫ W ≅ W ≫ S)
    (rs : lp ≫ S ≫ r ≅ s)
    (rw : lp ≫ W ≫ r ≅ w)
    (th : r ≫ lp ≅ 𝟙 o1)
    (s1 : S ≫ W ≅ T)
    (s2 : W ≫ S ≅ T)
    (a : up ≅ lp)
    (b : u ≅ r)
    (hu : (𝟙 (up ≫ S ≫ u) ⊗≫ bu.hom ⊗≫ 𝟙 (s) : up ≫ S ≫ u ⟶ s) = 𝟙 (up ≫ S ≫ u) ⊗≫ a.hom ▷ (S ≫ u) ⊗≫ (lp ≫ S) ◁ b.hom ⊗≫ rs.hom ⊗≫ 𝟙 (s))
    (hw : (𝟙 (up ≫ W ≫ u) ⊗≫ (up) ◁ n.hom ⊗≫ eps.hom ▷ (w) ⊗≫ 𝟙 (w) : up ≫ W ≫ u ⟶ w) = 𝟙 (up ≫ W ≫ u) ⊗≫ a.hom ▷ (W ≫ u) ⊗≫ (lp ≫ W) ◁ b.hom ⊗≫ rw.hom ⊗≫ 𝟙 (w))
    (hth : (𝟙 (r ≫ lp) ⊗≫ th.hom ⊗≫ 𝟙 (𝟙 o1) : r ≫ lp ⟶ 𝟙 o1) = 𝟙 (r ≫ lp) ⊗≫ b.inv ▷ (lp) ⊗≫ (u) ◁ a.inv ⊗≫ eta.inv ⊗≫ 𝟙 (𝟙 o1))
    (htl : (𝟙 (u) ⊗≫ eta.hom ▷ (u) ⊗≫ (u) ◁ eps.hom ⊗≫ 𝟙 (u) : u ⟶ u) = 𝟙 (u))
    (htr : (𝟙 (up) ⊗≫ (up) ◁ eta.hom ⊗≫ eps.hom ▷ (up) ⊗≫ 𝟙 (up) : up ⟶ up) = 𝟙 (up))
    (heta : (𝟙 (W) ⊗≫ eta.hom ▷ (W) ⊗≫ (u) ◁ np.inv ⊗≫ 𝟙 (u ≫ w ≫ up) : W ⟶ u ≫ w ≫ up) = 𝟙 (W) ⊗≫ (W) ◁ eta.hom ⊗≫ n.hom ▷ (up) ⊗≫ 𝟙 (u ≫ w ≫ up))
    (hx : (𝟙 (S ≫ W) ⊗≫ x.hom ⊗≫ s2.hom ⊗≫ 𝟙 (T) : S ≫ W ⟶ T) = 𝟙 (S ≫ W) ⊗≫ s1.hom ⊗≫ 𝟙 (T)) :
    (𝟙 (s ≫ w) ⊗≫ rs.inv ▷ (w) ⊗≫ (lp ≫ S ≫ r) ◁ rw.inv ⊗≫ (lp ≫ S) ◁ (th.hom ▷ (W ≫ r)) ⊗≫ (lp) ◁ (s1.hom ▷ (r)) ⊗≫ (lp) ◁ (s2.inv ▷ (r)) ⊗≫ (lp ≫ W) ◁ (th.inv ▷ (S ≫ r)) ⊗≫ (lp ≫ W ≫ r) ◁ rs.hom ⊗≫ rw.hom ▷ (s) ⊗≫ 𝟙 (w ≫ s) : s ≫ w ⟶ w ≫ s) =
      𝟙 (s ≫ w) ⊗≫ bu.inv ▷ (w) ⊗≫ (up ≫ S) ◁ n.inv ⊗≫ (up) ◁ (x.hom ▷ (u)) ⊗≫ np.inv ▷ (S ≫ u) ⊗≫ (w) ◁ bu.hom ⊗≫ 𝟙 (w ≫ s) := by
  have hF1 := scalarBox_symmetry_bridge_scalar_in bu rs a b hu
  have hF1p := scalarBox_symmetry_bridge_scalar_out bu rs a b hu.symm
  have hF2 := scalarBox_symmetry_bridge_strand_in eps n rw a b hw
  have hF2p := scalarBox_symmetry_bridge_strand_out eps n rw a b hw.symm
  have hF3p := scalarBox_symmetry_bridge_theta_inv (W := W) eta th a b hth.symm
  have hF4 := scalarBox_symmetry_bridge_zigzag_inv eta eps htl
  have hF5 := scalarBox_symmetry_bridge_mate eta eps n np heta htr
  have hF6 := scalarBox_symmetry_bridge_merge x s1 s2 hx
  exact Eq.trans (scalarBox_symmetry_bridge_pasting_c1 rs rw th s1 s2 bu a eps eta n b hF1 hF2 hth)
    (Eq.trans (scalarBox_symmetry_bridge_pasting_c2 bu a eps eta n b s1 s2 th rs rw hF1p hF2p hF3p hF4)
    ((scalarBox_symmetry_bridge_pasting_c3 bu a n b s1 s2 eta eps x np hF5 hF6)))

end Pasting

/-- **The bridge (B), abstract** (any bicategory). A box `u' ⊙ S ⊙ u` with unit cell `bu : u' ⊙ S ⊙ u ≅ s` and centrality at `w`
pasted from `n⁻¹` (`u` is natural at `w`), `x` (the scalar and the strand change places in their slots), `n'⁻¹` (`u'` is natural at
`w`); a stacking through `l' ⊙ − ⊙ r` with unit isomorphisms `ρs`, `ρw`, contraction `θ : r ⊙ l' ≅ 𝟙` and merges `σ₁`, `σ₂`. If
(`htl`, `htr`) `η`, `ε` satisfy the two triangle identities; (`hη`) `η` is a modification at `w` (in the solved form of the landed
lemmas); (`hu`, `hw`, `hθ`) the two frames are compared by `a : u' ≅ l'`, `b : u ≅ r` — the box's unit cell is `ρs` behind the
comparison, the reading of the strand through `u` (`n`, then the counit) is `ρw` behind the comparison, and `θ` is the inverse unit
behind it; (`hx`) the interchange is the first merge against the second — then stack / unstack is the centrality of the box between
its unit cells.

Proof (in words; the moves). Left side. By `hu`, `hw` the first two cells are `bu⁻¹ ▷ w`, the comparison `a`, `b` at the first box,
`ε⁻¹` and `n⁻¹` in front of `w`, the comparison at the second box; by `hθ` the contraction undoes `b` at the first box and `a` at the
second and removes `u ⊙ u'` by `η⁻¹`. The inverse counit and `η⁻¹` meet at `u` across `n⁻¹` (one interchange): the left triangle
`htl` leaves `u' ◁ S ◁ n⁻¹`. The unstacking is the same read backwards with the roles of `S`, `W` exchanged; there `ε⁻¹`, `n⁻¹`, `η⁻¹`
stand around `w ⊙ u'` and are `n'` by `hη` and the right triangle `htr` (the mate). What is left between is the comparison at the
two outer letters, `σ₁`, `σ₂⁻¹` and the comparison inverted: the comparisons cancel across the merges (two interchanges) and
`σ₁ ≫ σ₂⁻¹ = x` by `hx`. -/
theorem scalarBox_symmetry_bridge {B' : Type u} [Bicategory.{w, v} B'] {i j : B'}
    {u : j ⟶ i} {u' : i ⟶ j} {l' : i ⟶ j} {r : j ⟶ i} {s w : i ⟶ i} {S W T : j ⟶ j}
    (η : 𝟙 j ≅ u ≫ u') (ε : u' ≫ u ≅ 𝟙 i)
    (bu : u' ≫ S ≫ u ≅ s) (n : W ≫ u ≅ u ≫ w) (n' : w ≫ u' ≅ u' ≫ W) (x : S ≫ W ≅ W ≫ S)
    (ρs : l' ≫ S ≫ r ≅ s) (ρw : l' ≫ W ≫ r ≅ w) (θ : r ≫ l' ≅ 𝟙 j) (σ₁ : S ≫ W ≅ T) (σ₂ : W ≫ S ≅ T)
    (a : u' ≅ l') (b : u ≅ r)
    (htl : leftZigzag η.hom ε.hom = (λ_ u).hom ≫ (ρ_ u).inv)
    (htr : rightZigzag η.hom ε.hom = (ρ_ u').hom ≫ (λ_ u').inv)
    (hη : η.hom ▷ W ≫ (α_ u u' W).hom ≫ u ◁ n'.inv =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ η.hom ≫ (α_ W u u').inv ≫ n.hom ▷ u' ≫ (α_ u w u').hom)
    (hu : bu.hom = a.hom ▷ (S ≫ u) ≫ l' ◁ S ◁ b.hom ≫ ρs.hom)
    (hw : u' ◁ n.hom ≫ (α_ u' u w).inv ≫ ε.hom ▷ w ≫ (λ_ w).hom = a.hom ▷ (W ≫ u) ≫ l' ◁ W ◁ b.hom ≫ ρw.hom)
    (hθ : θ.hom = b.inv ▷ l' ≫ u ◁ a.inv ≫ η.inv)
    (hx : x.hom ≫ σ₂.hom = σ₁.hom) :
    (𝟙 _ ⊗≫ ρs.inv ▷ w ⊗≫ (l' ≫ S ≫ r) ◁ ρw.inv ⊗≫ (l' ≫ S) ◁ θ.hom ▷ (W ≫ r) ⊗≫ l' ◁ σ₁.hom ▷ r ⊗≫ l' ◁ σ₂.inv ▷ r ⊗≫
        (l' ≫ W) ◁ θ.inv ▷ (S ≫ r) ⊗≫ (l' ≫ W ≫ r) ◁ ρs.hom ⊗≫ ρw.hom ▷ s ⊗≫ 𝟙 _ : s ≫ w ⟶ w ≫ s) =
      𝟙 _ ⊗≫ bu.inv ▷ w ⊗≫ u' ◁ S ◁ n.inv ⊗≫ u' ◁ x.hom ▷ u ⊗≫ n'.inv ▷ (S ≫ u) ⊗≫ w ◁ bu.hom ⊗≫ 𝟙 _ := by
  have hu' : (𝟙 ((u') ≫ (S) ≫ (u)) ⊗≫ (bu).hom ⊗≫ 𝟙 ((s)) : (u') ≫ (S) ≫ (u) ⟶ (s)) = 𝟙 ((u') ≫ (S) ≫ (u)) ⊗≫ (a).hom ▷ ((S) ≫ (u)) ⊗≫ ((l') ≫ (S)) ◁ (b).hom ⊗≫ (ρs).hom ⊗≫ 𝟙 ((s)) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((u') ≫ (S) ≫ (u)) ⊗≫ t ⊗≫ 𝟙 ((s))) hu) ?_) <;> bicategory
  have hw' : (𝟙 ((u') ≫ (W) ≫ (u)) ⊗≫ ((u')) ◁ (n).hom ⊗≫ (ε).hom ▷ ((w)) ⊗≫ 𝟙 ((w)) : (u') ≫ (W) ≫ (u) ⟶ (w)) = 𝟙 ((u') ≫ (W) ≫ (u)) ⊗≫ (a).hom ▷ ((W) ≫ (u)) ⊗≫ ((l') ≫ (W)) ◁ (b).hom ⊗≫ (ρw).hom ⊗≫ 𝟙 ((w)) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((u') ≫ (W) ≫ (u)) ⊗≫ t ⊗≫ 𝟙 ((w))) hw) ?_) <;> bicategory
  have hth' : (𝟙 ((r) ≫ (l')) ⊗≫ (θ).hom ⊗≫ 𝟙 (𝟙 (j)) : (r) ≫ (l') ⟶ 𝟙 (j)) = 𝟙 ((r) ≫ (l')) ⊗≫ (b).inv ▷ ((l')) ⊗≫ ((u)) ◁ (a).inv ⊗≫ (η).inv ⊗≫ 𝟙 (𝟙 (j)) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((r) ≫ (l')) ⊗≫ t ⊗≫ 𝟙 (𝟙 (j))) hθ) ?_) <;> bicategory
  have htl' : (𝟙 ((u)) ⊗≫ (η).hom ▷ ((u)) ⊗≫ ((u)) ◁ (ε).hom ⊗≫ 𝟙 ((u)) : (u) ⟶ (u)) = 𝟙 ((u)) := by
    have h := htl
    simp only [leftZigzag] at h
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((u)) ⊗≫ t ⊗≫ 𝟙 ((u))) h) ?_) <;> bicategory
  have htr' : (𝟙 ((u')) ⊗≫ ((u')) ◁ (η).hom ⊗≫ (ε).hom ▷ ((u')) ⊗≫ 𝟙 ((u')) : (u') ⟶ (u')) = 𝟙 ((u')) := by
    have h := htr
    simp only [rightZigzag] at h
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((u')) ⊗≫ t ⊗≫ 𝟙 ((u'))) h) ?_) <;> bicategory
  have heta' : (𝟙 ((W)) ⊗≫ (η).hom ▷ ((W)) ⊗≫ ((u)) ◁ (n').inv ⊗≫ 𝟙 ((u) ≫ (w) ≫ (u')) : (W) ⟶ (u) ≫ (w) ≫ (u')) = 𝟙 ((W)) ⊗≫ ((W)) ◁ (η).hom ⊗≫ (n).hom ▷ ((u')) ⊗≫ 𝟙 ((u) ≫ (w) ≫ (u')) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((W)) ⊗≫ t ⊗≫ 𝟙 ((u) ≫ (w) ≫ (u'))) hη) ?_) <;> bicategory
  have hx' : (𝟙 ((S) ≫ (W)) ⊗≫ (x).hom ⊗≫ (σ₂).hom ⊗≫ 𝟙 ((T)) : (S) ≫ (W) ⟶ (T)) = 𝟙 ((S) ≫ (W)) ⊗≫ (σ₁).hom ⊗≫ 𝟙 ((T)) := by
    refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 ((S) ≫ (W)) ⊗≫ t ⊗≫ 𝟙 ((T))) hx) ?_) <;> bicategory
  have key := scalarBox_symmetry_bridge_pasting η ε bu n n' x ρs ρw θ σ₁ σ₂ a b hu' hw' hth' htl' htr' heta' hx'
  refine Eq.trans ?_ (Eq.trans key ?_) <;> bicategory

end Cattrace
