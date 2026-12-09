import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_stmt

/-! # `XiCoreL_S1Transport.Letter1_stmt`: letter 1 (`s2^Z`, Z) of the transport (T) — statement

STATEMENT MODULE (G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter1_stmt`; one `sorry`,
`xcLS1_tLet1`; helpers `xcLS1_t`; owner: a taker (twin of letter 3 under `tlComp₂₂ A (tlComp₂₂ A* ·)`)). The taker replaces only the `sorry` (helpers above the theorem, or in a helper module
`…S1Transport.Letter1` importing `Letters` + `Tools`/`HoleFree`/`Lifts`/`Letter6`); the statement text is frozen.

## What it says
`xcLS1_tStair d M N P` (Tools) is the `squarePaste` staircase of G4's six bricks on the segment `W39 ≫ C7 ≅ C0 ≫ W45`, `xcLS1_tCell d` (Defs) the transport of
the sink along the hole-word station `xcLS1_HWZ` read backwards, with its unit removal, between the bridges. Letter 1 carries the sink from station 1 to
station 0: G4's brick is the transport-and-erase square of the hole-word letter `xcLS1_tL1` (`squarePaste (Word.transport F L) (Word.eraseNat L)`, inverted),
between the pair-grouping bookkeeping `rebr (G1 ⬝ AIn1) (AIn0 ⬝ L1σ)`, the sink forms `xcLS1_tσ1`, `xcLS1_tσ0`, the fired bookkeeping
`rebr (L1.erase) F1` and the merges into G4's sinks (the station data: `XiCoreL_S1Transport.Letters`).

## Route
G4's brick is `sinkAcrossZ d Z W T E E'` (BricksB; `g1eBSinkZAcross1/2`): the pair IN FRONT of the bundle `Z` (`c7SinkOn d Z`), the strands of `Z` unnested
by `E` before and re-nested by `E'` after; core `braidNat (c7SinkOn d Z) (𝟙 W)` (`sinkAcrossZF_eq_core`, `rfl`), ends `sinkAcrossZ1F`/`sinkAcrossZ7F`
(`= tlComp₂₂ W …`, `sinkAcrossZ7F_eq_tlComp₂₂`). The hole-word letter `xcLS1_tLk` (Tools) has the bundle `(u ⊗ Z')` with `Z'` the strands of `Z` after the pair,
nested letter by letter (reshape it first to a G4-shaped hole-word by `xcLS1_t_squarePaste_rebr`, Letter6, if convenient). Same recipe as the W shape with the
roles of the two blocks exchanged: split `braidNat (c7SinkOn d Z) (𝟙 W)` by `braidNat_comp` on the FIRST argument into the `a•`-square (bookkeeping), the
`(F ⊗ U_Z)`-square (the transport letter) and the `L_Z`-square (the erase letter), the nesting ends by `sinkRegroup`/`sinkBottomPast_eq_compNat`, the
bundle re-bracketing by the `*_eq_rebr` lemmas folded into the statement's `rebr`s.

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
/-- **Letter 1 (`s2^Z`, Z)**: G4's brick is the transport-and-erase of the hole-word letter between the bridges. -/
theorem xcLS1_tLet1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    tlComp₂₂ A (tlComp₂₂ d.dual (g1eBSinkZAcross1 d M N P)) =
      whiskerLeftIso _ (xcLS1_tM1 d).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d)) (xcLS1_tLet1_br d)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tσ1 d).symm ≪≫
        (squarePaste (Word.transport d.coevDual (xcLS1_tL1 d))
          (Word.eraseNat (xcLS1_tL1 d) (xcLS1_tL1_proper d) (xcLS1_tL1_holes d))).symm ≪≫
        whiskerRightIso (xcLS1_tσ0 d) _ ≪≫
        whiskerLeftIso _ (rebr ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (xcLS1_tF1 d) (xcLS1_tLet1_brE d))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tM0 d) _ := by
  have h := (xcLS1_t_Z_sq A (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d) d.coevDual (xcLS1_tL1_eZ d) (xcLS1_tL1_eT d) (xcLS1_tL1_en d) (xcLS1_tL1_en' d)
    (xcLS1_tL1_ιZ d) (xcLS1_tL1_ιT d) (xcLS1_tL1_ιn d) (xcLS1_tL1_ιn' d)).trans
    (xcLS1_tlift_skel_refl_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  show tlComp₂₂ A (tlComp₂₂ d.dual (sinkAcrossZF d.coevDual (xcLS1_tL1_Z d).eval A (xcLS1_tL1_T d).eval (xcLS1_tL1_Ew d).eval
    (xcLS1_tL1_E'w d).eval)) = _
  rw [h]
  erw [xcLS1_tlift_skel_tlComp₂₂ d.dual, xcLS1_tlift_skel_tlComp₂₂ A]
  unfold xcLS1_tlift_skel
  erw [xcLS1_tL1_sq_lifted, xcLS1_t5_conj_mid, xcLS1_t5_conj_outer]
  rw [xcLS1_tL1_front, xcLS1_tL1_back]
  erw [xcLS1_tL1_Mstart]
  rfl

end

end TwoDualizableData

end Cattrace
