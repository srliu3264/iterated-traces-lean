import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-! # `XiLAssemblyEvSq`: the event-level exchange square of the F7 assembly (F6.2, F6.4) — one generic lemma and the inventory of its instances

G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:59Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyEvSq`; no `sorry` (`xla_evSq` is proved). The F6.2/F6.4 squares of the left assembly
are all instances of ONE exchange: an event cell `θ : f ≅ f'` on a prefix factor of the ≫-chain against a cell `η : g ≅ g'` on the factors after it
(`whisker_exchange`); the two sides' event-pass cells are the SAME cells (checked on the step definitions): the B side's "slot step undone" cells
`g1eBCarry39U<k>` are `(srcBottomPast …).symm`, `(sinkBottomPast …).symm`, `(blockInterchange …).symm` whiskered, so `(U<k>).symm` is the A side's
form (`Iso.symm_symm`).

## The instances (A move ↔ B move; the common cell)
* `E8` past `Ed`: A1 ↔ B1 (`U1`), `srcBottomPast d.evDual (Ed)`; past `Ca`: A2 ↔ B4 (`U4`); past `E6`: A3 ↔ B9 (`U8`); past `N`: A8 ↔ B19 (`U10`,
  `srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))`); past `M`: A9 ↔ B20 (`U11`, `blockInterchange M …`); past `C5`: A10 ↔ B21 (`U12`,
  `srcBottomPast d.coev …`); past `Eb`: A11 ↔ B22 (`U13`); past `C1`: A12 ↔ B23 (both `srcBottomPast d.coev …`); past `G1`: B18 (`U9`) only
  (A's `G1` is inside the braid word: the ladder's EV rung).
* `P` past `C7`: A13 ↔ B28 (`sinkBottomPast d.coevDual (P ⊗ₘ …)`); past `Ed`: A14 ↔ B3 (`U3`, `blockInterchange P (Ed)`); past `Ca`: A15 ↔ B6 (`U6`);
  past `E6`: A16 ↔ B27 (`U16`); past `β3`, `β2` (A: `gamma1JStep38`, `40`) ↔ past `s7`, `s5`, `G1` (B29, 31, 37): the box ladder's EV rungs.
* `C7` past `Ed`, `Ca` (B2 `U2`, B5 `U5`), past `s8`, `E6` (B24 `U14`, B25 `U15`) and `E6, Ca, Ed` past `C7` (`gamma1S4Step53–55`), `E6` past `s8`
  (B7 `U7`), `E8` past `s8` (B8): F6.4 — the sinks moved to the tail, `sinkBottomPast`/`srcBottomPast` cells against the braid-word cells.
Each instance is `xla_evSq` at the event cell (whiskered under the prefix events before it) and the braid-word cell at the factors after it; the
assembly's prover applies it inline (`rw [xla_evSq]` after `whiskerLeftIso` congruence), no further statements. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

namespace TwoDualizableData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- **The exchange square**: a cell on the first factor and a cell on the second factor of a composite commute. -/
theorem xla_evSq {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} (θ : f ≅ f') (η : g ≅ g') :
    whiskerRightIso θ g ≪≫ whiskerLeftIso f' η = whiskerLeftIso f η ≪≫ whiskerRightIso θ g' := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact (whisker_exchange θ.hom η.hom).symm

end TwoDualizableData

end Cattrace
