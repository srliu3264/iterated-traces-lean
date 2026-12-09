import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1CellB2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPi
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Cores
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqA
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqB
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqC
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqD1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqD2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqE3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Assemble

/-! # `XiCoreL_TenZ`: the frame conversion commutes with γ₁'s parts — `xcLS1_cell ≪≫ xL_tenPi = xL_coresTen` (F5)

FROZEN statement file (G3 left holder of `gamma1Slot_xi`, 2026-10-27 04:23Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ`).
One `sorry` (`xL_tenZ`); helpers `xL_tenZ_`. Profile: rebr + `syllepsis_tensor_rebrConj` + `hexS3` (the SINKT squares in Word form). Taker: G2.
CORES_L.md §0 (the finding: the left has no NU-placement core of its own — THIS is the identity that replaces it) and §3.4 F5.

## What it says
Three `rebrConj` chains over the ten strands `X₁ … X₁₀ : Obj B`, all between the same words — NO `rebr` is needed: `xcLS1_WZ = xcLAZ_W0`,
`xcLS1_WPi = xcLA_W0` and `xL_tpEnd = xcLE3_Wend` are the same words textually.
* `xcLS1_cell : (xcLS1_WZ …).eval ≅ (xcLS1_WPi …).eval` (XiCoreL_S1CellA1 … B2): the s1-extraction `E_s1'` — frame Z (`Π'^Z-lifted`: the bundle
  `Zb = X₅ ⊗ (X₆ ⊗ X₇)` in `s2^Z … s6^Z`, no `s1`) to γ₁'s frame (`Π' = G2a G2b G1 s1 s2 … s8`, `s1 = ⟦(1 2)▷(5 6)⟧`, `s2 … s8` on `X₇`): the `u|7`
  splits of the bundle letters, `ν(u,3)`, `ν(u,9)`, the interchanges, the merge into `s1`.
* `xL_tenPi : (xcLA_W0 …).eval ≅ (xL_tpEnd …).eval` (XiCoreL_TenPi): γ₁'s `Ξ⁻¹ = A ≪≫ B ≪≫ … ≪≫ E3` in γ₁'s frame as Word chains (G4's atom
  order; `XiCoreL_TenEqA … E3` identify them with G4's cells).
* `xL_coresTen : (xcLAZ_W0 …).eval ≅ (xcLE3_Wend …).eval` (XiCoreL_Cores): the eight left cores' TEN sides composed — γ₁'s parts in FRAME Z
  (the same rules with `Zb` for `7`, without the s1 steps D2.5, E1.6, E2.7, E3.1–E3.4, E3.7).
The statement: `xcLS1_cell ≪≫ xL_tenPi = xL_coresTen` — converting the frame first and then running γ₁'s parts in γ₁'s frame is running them in
frame Z. With `xL_coresTen = xL_coresSlot` (the eight cores) and `XiCoreL_Reorder` this carries `gamma1Xi` to the slot's lifted `Ξ^Z` (F7).

## Route
Factor by factor from the left: each factor of `xL_tenPi` meets the frame conversion's factors on the same letter —
* a hexagon split/merge of an s-letter on `7` in γ₁'s frame against the `u|7` split of the same letter's `Zb` form in `xcLS1_cell`: `hexS3_*`
  (the three-fold split `⟦(X Y)▷(u 7)⟧` in the two orders), `hexRVar₁W`/`hexSVar₁W` compatibilities;
* `ν(7,3)`, `ν(7,9)` (parts B, C) against frame Z's `ν(Zb,3)`, `ν(Zb,9)` with `xcLS1_cell`'s `ν(u,3)`, `ν(u,9)`: `syllepsis_tensor_rebrConj`
  (the syllepsis of a tensor is the two syllepses);
* the interchanges and the exchange cells: `rebrConj_exchange`, `rebrConj_ctx`, `nu_braidNat_rebrConj`-type laws where `ν` passes a block;
* the s1 steps (D2.5, E1.6, E2.7: `G1`, `⟦(3 4)▷8⟧`, `β2` past `s1`; E3.1–E3.4, E3.7: the split of `s1` and the merges with `⟦2▷7⟧`, `⟦1▷7⟧`) against
  `xcLS1_cell`'s production of `s1` (`(hexSVar₁W X₁ X₂ u)⁻¹`, `s1` past `s2`): `rebrConj_trans_symm_self`, `hexS3`;
* the remaining `rebr`s compose (`rebr_hom_trans`). Expect long compiles; cut by parts (A, B, C, D1, D2, E1, E2, E3) into part lemmas, each
  "frame conversion restricted to the letters the part touches", if one exceeds 40 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **The frame conversion commutes with γ₁'s parts (F5)**: the s1-extraction followed by γ₁'s `Ξ⁻¹` in γ₁'s frame is γ₁'s `Ξ⁻¹` in frame Z. -/
theorem xL_tenZ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xcLS1_cell X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_tenPi X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xL_coresTen X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  unfold xL_tenPi xL_coresTen
  rw [xL_tenZ_sq_reassoc (xL_tenZ_sqA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), Iso.trans_assoc, xL_tenZ_sq_reassoc (xL_tenZ_sqB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), xL_tenZ_sq_reassoc (xL_tenZ_sqC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), xL_tenZ_sq_reassoc (xL_tenZ_sqD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), xL_tenZ_sq_reassoc (xL_tenZ_sqD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), xL_tenZ_sq_reassoc (xL_tenZ_sqE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), xL_tenZ_sq_reassoc (xL_tenZ_sqE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀), xL_tenZ_sqE3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀]

end

end TwoDualizableData

end Cattrace
