import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HWAt
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.HexagonClassesAtUnit

/-!
# The unit companion "Prefix" of (Σ), part `UnitStock`

The canonical stock at the unit: `β := braidUnitBetaIso`, `b₂a`, `b₂'ā` (BU/BL's landed trivialisations at that `β`) and the stock
reading `pxVarRTriv` of the target word of `R_1(I,I,I)`. Definitions only; shared by the Prefix and the Suffix item.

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

open MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- The canonical `β`. -/
abbrev pxBeta : braid I I ≅ 𝟙 (I ⊗ I) := braidUnitBetaIso
/-- `b₂ = b_{I⊗I,I} ≅ a` at the canonical `β`. -/
abbrev pxB₂a : braid (I ⊗ I) I ≅ assoc I I I := Shuffle22.b₂aTriv pxBeta
/-- `b₂' = b_{I,I⊗I} ≅ a•` at the canonical `β`. -/
abbrev pxB₂'ā : braid I (I ⊗ I) ≅ assocInv I I I := Shuffle22.b₂'āTriv pxBeta

/-- The stock reading of the target word of `R_1(I,I,I)`: `a• ⊙ (b ⊗ U) ⊙ a ⊙ (U ⊗ b) ⊙ a• ≅ a•` (`refRTgt β`, then the unit of `a` inverted). -/
def pxVarRTriv :
    assocInv I I I ≫ (braid I I ⊗ₘ 𝟙 I) ≫ assoc I I I ≫ (𝟙 I ⊗ₘ braid I I) ≫ assocInv I I I ≅ assocInv I I I :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv I I I) (whiskerRightIso (refRTgt pxBeta) (assocInv I I I)) ≪≫
    whiskerLeftIso (assocInv I I I) (assocUnit I I I).symm ≪≫ ρ_ _

end Braided

end Cattrace.BraidedMonoidalBicategory
