import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitSegOuter
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.XiUnitSegMid

/-!
# The unit companion "Prefix" of (Σ), part `XiUnit`

Region A6: **`Ξ_{I,I,I}` at the stock** — `threeBlockXiIso I I I = pxXiRef₀ ≪≫ pxXiRef₈.symm`, i.e. `Λ ≅ a• ⊙ a ⊙ a• ≅ Ρ` through `b₂'ā` twice
and `b₂a⁻¹`. The one theorem the Prefix and the Suffix item share; nothing Prefix-only is in this module or below it.

DAG node `lem_three_block_swaps_residue_prefix_units` (G2's node, the unit companion "Prefix" of the lower swaps residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; proved by G3 hand PX under the text protocol, split `REGIONS.md` of 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111); the region
decomposition is the agent's (direct, from Stay's axioms through landed lemmas; no coherence theorem). Conventions: `I := unitObj B`,
composition diagrammatic, `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`, `b₂' = b_{I,I⊗I}`, `a = a_{I,I,I}`; the canonical stock is `β := braidUnitBetaIso`,
`b₂a := Shuffle22.b₂aTriv β : b₂ ≅ a`, `b₂'ā := Shuffle22.b₂'āTriv β : b₂' ≅ a•`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Symmetric

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **A6.** `Ξ_{I,I,I}` is the stock transport `Λ ≅ a• ⊙ a ⊙ a• ≅ Ρ` (`b₂'ā` twice, `b₂a⁻¹` once). -/
theorem threeBlockXiIso_unit_eq_stock : threeBlockXiIso I I I = pxXiRef₀ (B := B) ≪≫ pxXiRef₈.symm := by
  rw [threeBlockXiIso_unit_eq_segs, pxXiSeg₁_eq_stock, pxXiSeg₂_eq_stock, pxXiSeg₃_eq_stock]
  ext
  simp

end Symmetric

end Cattrace.BraidedMonoidalBicategory
