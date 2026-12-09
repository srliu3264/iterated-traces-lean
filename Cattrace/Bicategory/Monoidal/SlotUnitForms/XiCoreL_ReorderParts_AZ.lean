import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZWords
-- the proof (G2 aed0): the chains as their factors (`xL_rpAZp_seq/ieq/ceq`, AZProof2/4/3), the tail `xL_rpAZp_tail` (AZProof5) and the head `xL_rpAZp_head` (AZProof11); all reached through AZProof11
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof11

/-! # `XiCoreL_ReorderParts_AZ`: the AZ block with the two interchanges of `G1`: slot rules `B1 B13 B14 B15 B2 B16 B17 B18 B19 B20` = `xL_reorderIC ≪≫ xcLAZ_slot`

FROZEN statement file (G2 worker ad64 for G3's F4 = `XiCoreL_Reorder`; 2026-10-27 06:09Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZ`). One `sorry` (`xL_reorderParts_AZ`); the chain
`xL_rpAZ_slot`, its stations and braids theorems are in `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZWords` (definitions module; the proof modules
`XiCoreL_ReorderParts_AZProof<k>` import that module and are imported here). Statement text byte-identical to the first landing.

the AZ block with the two interchanges of `G1`: slot rules `B1 B13 B14 B15 B2 B16 B17 B18 B19 B20` = `xL_reorderIC ≪≫ xcLAZ_slot`

## Op list (slot, LHS order of `(xL_slotLift)⁻¹`, lifted to the ten strands) ↔ core ops (`xL_reorderIC` IC₃₈ IC₃₉, then `xcLAZ_slot` #0–#6)
* B1 `hexRVar₁W X₃ X₄ Zb` (HR split of `G2a^Z = ⟦3▷(4 Zb)⟧ → ⟦3▷4⟧ ⟦3▷Zb⟧`) ↔ AZ#0
* B13 `icW'`: `G1 = ⟦8▷9⟧` right past `⟦3▷4⟧`; B14 `icW'`: `G1` right past `⟦3▷Zb⟧` ↔ together IC₃₈ (`G1` right past the UNSPLIT `G2a^Z`)
* B15 `icW'`: `G1` right past `G2b^Z = ⟦4▷Zb⟧` ↔ IC₃₉ (same cell; in the core it fires before B1/B2, here after)
* B2 `hexSVar₁W Zb X₄ X₃` (HS split of `s2^Z = ⟦(Zb 4)▷3⟧ → ⟦4▷3⟧ ⟦Zb▷3⟧`) ↔ AZ#1
* B16 `icW'`: `G1` right past `⟦4▷3⟧` ↔ AZ#2 (G3's "B13–16 reduced to one")
* B17 `(hexSVar₁W X₄ X₃ Zb).symm` (merge `⟦3▷Zb⟧ ⟦4▷Zb⟧ → ⟦(4 3)▷Zb⟧`) ↔ AZ#3; B18 `(ybW' X₄ X₃ Zb).symm` ↔ AZ#4; B19 `hexSVar₁W X₃ X₄ Zb` ↔ AZ#5; B20 `nuW X₃ X₄` ↔ AZ#6

## Law set
* At the IC spots (B15 ↔ IC₃₉, B16 ↔ AZ#2, and B13+B14 ↔ IC₃₈) the interchange atoms may differ by an inert-strand block shift (the core's `icW' u v` keeps an inert strand on the other side of the block boundary than the slot's): a8b00's AlignTools (`xLal_ctx_icW'_rebr_blocks → xLal_ctx_icW'_conj → xLal_ctx_icW'_shift → rebr_blocks → rebrConj_ctx'`), as adec found for region B's B21/B23 — "same cell up to an inert-strand block shift", not disputed.
* `icW_natural_left_rebrConj` / `icW_natural_right_rebrConj` (XiNormalForm l.880, IcBlockShift l.222) and `icW_comp_left_rebrConj` / `icW'_comp_right_rebrConj` (XiNormalForm l.837, XiKillTools l.94): the interchange of `G1` past `G2a^Z` is natural in the HR split `η = hexRVar₁W X₃ X₄ Zb : G2a^Z ≅ ⟦3▷4⟧ ⊙ ⟦3▷Zb⟧`, and the interchange past the composite is the composite of the two interchanges: `IC₃₈ ; B1 = B1 ; B13 ; B14` (the stations in between are `rebr`-related; `rebrConj_ctx`/`rebrConj_conj` for the contexts).
* `rebrConj_exchange` (XiNormalForm l.1559) with af404's explicit words for the disjoint moves: B15 (= IC₃₉) past B1 and B2 (the core fires IC₃₉ before the splits); words: `lean/.sandbox/G3/rightA/xiL/cores/reorder_words_blocks_BLK4_B15.lean.txt` and `reorder_schedule_blocks.json` (read-only; the LHS-side moves that brought B13–B15 next to B1 are already in the frame).
* `rebrConj_ctx` (MergeAssoc l.474) / `rebrConj_congr_of_hom` for the 1:1 factors B2, B16–B20 whose core stations differ from the slot stations only by bracketing (equal braids).

## Complete natural-language proof
Both sides are `rebrConj` chains between the same words `xL_rW0` (G1 first) and `xcLAZ_Wend`. (1) In the slot chain, commute B15 (the interchange of `G1` with `G2b^Z`, letters 0 and 2 of `xL_rW0`) to the front past B2 and B1? — no: B15 acts on `G1` and `⟦4▷Zb⟧`, B1 on `⟦3▷(4 Zb)⟧`; they are disjoint, so by `rebrConj_exchange` the chain `B1 B13 B14 B15` equals `B15' B1 B13 B14` with `B15'` the same cell on `xL_rW0`; `B15'` is exactly IC₃₉ … wait, IC₃₈ (G1 past `G2a^Z`) comes first in the core. Order the slot chain as `B1 ; B13 ; B14 ; B15 ; B2 ; …`; apply the naturality law to `B1 ; B13 ; B14`: `icW_natural_*` moves the HR split `B1` to the right of the interchange of `G1` past the unsplit `G2a^Z`, and `icW'_comp_right_rebrConj` identifies the interchange past the composite `⟦3▷4⟧ ⊙ ⟦3▷Zb⟧` with `B13 ; B14`; this yields `IC₃₈ ; B1 ; B15 ; B2 ; …` up to `rebr`s. (2) Exchange `B15` leftward past `B1` (disjoint letters, `rebrConj_exchange` with the BLK4_B15 words transported to this station) to get `IC₃₈ ; IC₃₉ ; B1 ; B2 ; B16 ; B17 ; B18 ; B19 ; B20` = `xL_reorderIC ≪≫ xcLAZ_slot` factor by factor; (3) align every factor's context with the core's (`rebrConj_ctx`: equal braids) and merge the bookkeeping `rebr`s (`rebr_hom_trans`). No `bicategory` call is needed; all steps are landed `rebrConj` laws on explicit words.

## Size estimate
10 slot factors, 9 core factors; one naturality bridge (3 lemma applications), one exchange, 7 context alignments. Expected proof compile ≤ 10 s on top of the definitions (this file measures with the `sorry` as recorded in REGIONS.md).

## af404's exchange words (frame side)
Steps BLK2_B13, BLK3_B14, BLK4_B15 (G1's moves to the front, next to B1), BLK6_B16 … BLK10_B20 of `reorder_schedule_blocks.json` bring the block's ops to the front of the LHS; only BLK4_B15's words re-enter this statement (IC₃₉ before B1).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option linter.unusedVariables false

set_option maxHeartbeats 4000000 in
/-- **Regional statement AZ of F4**: the slot's literal rules of this block equal the cores' chain. -/
theorem xL_reorderParts_AZ (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : xL_rpAZ_slot X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = xL_reorderIC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xcLAZ_slot X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  rw [xL_rpAZp_seq, xL_rpAZp_ieq, xL_rpAZp_ceq, xL_rpAZp_tail]
  have h := congrArg (fun e => e ≪≫ (xL_rpAZp_cF1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_head X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
  simp only [Iso.trans_assoc] at h
  rw [h, Iso.trans_assoc]

end

end TwoDualizableData

end Cattrace
