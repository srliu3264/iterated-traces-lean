import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# `fixed`: an opaque wrapper for 2-cells (a performance device for the `bicategory` tactic)

A long `⊗≫`-chain of whiskered 2-cells is normalised by the `bicategory` tactic atom by atom, so a `calc` step that regroups two or
three adjacent atoms still pays for the whole chain (≈ 15–20 s on the 40-atom chains of R4a). `fixed θ` is `θ` itself, through a `def`
the tactic does not unfold: the wrapped block counts as one atom. Wrap the untouched prefix and suffix of a chain in `fixed`, work on
the few atoms between them, and re-split a wrapped block by `simp only [fixed]` (or `fixed_eq`) on that block alone. No mathematics:
`fixed θ = θ` by `rfl`. Generic (`Bicategory C`), namespace `Cattrace.Bicategory`.

Approved by the G1 lead 2026-11-18 as G1's generic module (R4a, `lem_three_block_openings_residue_tail_pentagon`, hand LA).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- `fixed θ` is `θ`; the `def` hides `θ` from the `bicategory` tactic, which then treats the wrapped block as one atom. -/
def fixed {a b : C} {f g : a ⟶ b} (θ : f ⟶ g) : f ⟶ g := θ

/-- `fixed θ = θ` (by `rfl`): the way to re-split a wrapped block, `simp only [fixed_eq]` on that block. -/
@[simp] theorem fixed_eq {a b : C} {f g : a ⟶ b} (θ : f ⟶ g) : fixed θ = θ := rfl

end Cattrace.Bicategory
