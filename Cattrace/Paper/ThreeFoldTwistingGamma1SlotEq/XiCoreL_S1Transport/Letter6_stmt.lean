import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6

/-! # `XiCoreL_S1Transport.Letter6_stmt`: letter 6 (`s7`, hole-free) of the transport (T) — statement

STATEMENT MODULE (G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6_stmt`; one `sorry`,
`xcLS1_tLet6`; helpers `xcLS1_t`; owner: a450e (hole-free, depth 0)). The taker replaces only the `sorry` (helpers above the theorem, or in a helper module
`…S1Transport.Letter6` importing `Letters` + `Tools`/`HoleFree`/`Lifts`/`Letter6`); the statement text is frozen.

## What it says
`xcLS1_tStair d M N P` (Tools) is the `squarePaste` staircase of G4's six bricks on the segment `W39 ≫ C7 ≅ C0 ≫ W45`, `xcLS1_tCell d` (Defs) the transport of
the sink along the hole-word station `xcLS1_HWZ` read backwards, with its unit removal, between the bridges. Letter 6 carries the sink from station 6 to
station 5: G4's brick is the transport-and-erase square of the hole-word letter `xcLS1_tL6` (`squarePaste (Word.transport F L) (Word.eraseNat L)`, inverted),
between the pair-grouping bookkeeping `rebr (G6 ⬝ AIn6) (AIn5 ⬝ L6σ)`, the sink forms `xcLS1_tσ6`, `xcLS1_tσ5`, the fired bookkeeping
`rebr (L6.erase) F6` and the merges into G4's sinks (the station data: `XiCoreL_S1Transport.Letters`).

## Route
`HoleFree.xcLS1_t_holeFree_sq` for the G4-shaped letter `whiskerL (atom none) (xcLS1_tFkw)` (Lifts; its transport is `whiskerNatLeft F (unitSwapIso ι ι g)` and its
unit removal the `glueLNat true` square, both by `rfl` + `Word.transport_id`, template `HoleFree.xcLS1_tL6g_transport/_eraseNat`), then the reshaping to the
station's own letter `xcLS1_tLk` by `xcLS1_t_squarePaste_rebr` (Letter6: `rebr_transport`/`rebr_eraseNat`; the `fill`-level rebr carried to the ten strands by
`rebr_subst`), the statement's `rebr`s identified by `xcLS1_t_assocInvNatR_eq_rebr` (Tools), `rebr_trans`, `rebr_compL`.

## Footprint
Standard axioms plus the bookkeeping node (`rebr`, `threeFoldBraid_quasistrictBookkeeping`, `rebr_transport`, `rebr_eraseNat`, `rebr_subst`). ≤ 20 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedSimpArgs false   -- the braid proofs share one `simp` set

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **Letter 6 (`s7`, hole-free)**: G4's brick is the transport-and-erase of the hole-word letter between the bridges. -/
theorem xcLS1_tLet6 (d : TwoDualizableData A) :
    sinkBottomPast d.coevDual (xcLS1_tE7 d) =
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tG6 d) (xcLS1_tAIn6w d)) (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)) (xcLS1_tLet6_br d)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tσ6 d).symm ≪≫
        (squarePaste (Word.transport d.coevDual (xcLS1_tL6 d))
          (Word.eraseNat (xcLS1_tL6 d) (xcLS1_tL6_proper d) (xcLS1_tL6_holes d))).symm ≪≫
        whiskerRightIso (xcLS1_tσ5 d) _ ≪≫
        whiskerLeftIso _ (rebr ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)) (xcLS1_tF6 d) (xcLS1_tLet6_brE d))) ≪≫
      (α_ _ _ _).symm := by
  rw [xcLS1_t_holeFree_sq d.coevDual (xcLS1_tE7 d) (xcLS1_tι6 d) (xcLS1_tι6 d),
    xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_tL6 d) (xcLS1_tL6g d) (xcLS1_tL6_proper d) (xcLS1_tL6g_proper d) (xcLS1_tL6_holes d)
      (xcLS1_tL6_br_pair d) (xcLS1_tL6_br_unit d) (xcLS1_tL6_br_fired d (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)),
    xcLS1_tL6g_transport, xcLS1_tL6g_eraseNat]
  exact xcLS1_t_hf0_assemble (xcLS1_tL6_kappa d)

end

end TwoDualizableData

end Cattrace
