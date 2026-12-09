import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter4

/-! # `XiCoreL_S1Transport.Letter4_stmt`: letter 4 (`s5`, hole-free) of the transport (T) — statement

STATEMENT MODULE (G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter4_stmt`; one `sorry`,
`xcLS1_tLet4`; helpers `xcLS1_t`; owner: a450e (hole-free, under `tlComp₂₂ A (tlComp₂₂ A* ·) = whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 A*) ·)`)). The taker replaces only the `sorry` (helpers above the theorem, or in a helper module
`…S1Transport.Letter4` importing `Letters` + `Tools`/`HoleFree`/`Lifts`/`Letter6`); the statement text is frozen.

## What it says
`xcLS1_tStair d M N P` (Tools) is the `squarePaste` staircase of G4's six bricks on the segment `W39 ≫ C7 ≅ C0 ≫ W45`, `xcLS1_tCell d` (Defs) the transport of
the sink along the hole-word station `xcLS1_HWZ` read backwards, with its unit removal, between the bridges. Letter 4 carries the sink from station 4 to
station 3: G4's brick is the transport-and-erase square of the hole-word letter `xcLS1_tL4` (`squarePaste (Word.transport F L) (Word.eraseNat L)`, inverted),
between the pair-grouping bookkeeping `rebr (G4 ⬝ AIn4) (AIn3 ⬝ L4σ)`, the sink forms `xcLS1_tσ4`, `xcLS1_tσ3`, the fired bookkeeping
`rebr (L4.erase) F4` and the merges into G4's sinks (the station data: `XiCoreL_S1Transport.Letters`).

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
/-- **Letter 4 (`s5`, hole-free)**: G4's brick is the transport-and-erase of the hole-word letter between the bridges. -/
theorem xcLS1_tLet4 (d : TwoDualizableData A) :
    tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (xcLS1_tE5 d))) =
      whiskerLeftIso _ (xcLS1_tM4 d).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tG4 d) (xcLS1_tAIn4w d)) (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)) (xcLS1_tLet4_br d)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tσ4 d).symm ≪≫
        (squarePaste (Word.transport d.coevDual (xcLS1_tL4 d))
          (Word.eraseNat (xcLS1_tL4 d) (xcLS1_tL4_proper d) (xcLS1_tL4_holes d))).symm ≪≫
        whiskerRightIso (xcLS1_tσ3 d) _ ≪≫
        whiskerLeftIso _ (rebr ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)) (xcLS1_tF4 d) (xcLS1_tLet4_brE d))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tM3 d) _ := by
  rw [xcLS1_tL4_core]
  erw [xcLS1_tlift_skel_tlComp₂₂ d.dual, xcLS1_tlift_skel_tlComp₂₂ A,
    tlComp₂₂_eq_whiskerNatLeft d.dual (xcLS1_tE5tr d), tlComp₂₂_eq_whiskerNatLeft d.dual (xcLS1_tE5er d),
    tlComp₂₂_eq_whiskerNatLeft A (whiskerNatLeft (𝟙 d.dual) (xcLS1_tE5tr d)),
    tlComp₂₂_eq_whiskerNatLeft A (whiskerNatLeft (𝟙 d.dual) (xcLS1_tE5er d))]
  simp only [tlWhisk_refl, Iso.trans_refl]
  exact (xcLS1_t_skel_assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (xcLS1_tL4_kappa d) (xcLS1_tL4_SP d)).symm

end

end TwoDualizableData

end Cattrace
