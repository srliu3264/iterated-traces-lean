import Cattrace.Bicategory.FixedAtom

/-!
# A tagged opaque wrapper for 2-cells (performance device, companion of `FixedAtom`)

`fixedT k θ` is `θ`, like `fixed θ` (FixedAtom), with a natural-number tag `k` carried along: the tag lets a proof unfold ONE
block by `simp only [fixedT_eq k]` (matched by the literal tag, no term to elaborate or to abstract) while the other blocks stay
opaque for `bicategory`. Used by the R4a chain lemmas (G1 hand LA): the untouched segments of a long `⊗≫`-chain are wrapped in
`fixedT k (…)` with distinct tags, re-partitioned step by step. Mathematically trivial; never needed in a statement about the
library's cells.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- `θ` itself, tagged by `k` (an opaque atom for the `bicategory` tactic; unfold one tag with `simp only [fixedT_eq k]`). -/
def fixedT (_k : ℕ) {a b : C} {f g : a ⟶ b} (θ : f ⟶ g) : f ⟶ g := θ

/-- `fixedT k θ = θ` (not a `simp` lemma: it is used with an explicit tag). -/
theorem fixedT_eq (k : ℕ) {a b : C} {f g : a ⟶ b} (θ : f ⟶ g) : fixedT k θ = θ := rfl

end Cattrace.Bicategory
