import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_stmt

/-! # `XiCoreL_S1Transport.Letter3_stmt`: letter 3 (`s4^Z`, Z) of the transport (T) — statement

STATEMENT MODULE (G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter3_stmt`; one `sorry`,
`xcLS1_tLet3`; helpers `xcLS1_t`; owner: a taker (Z shape, first instance)). The taker replaces only the `sorry` (helpers above the theorem, or in a helper module
`…S1Transport.Letter3` importing `Letters` + `Tools`/`HoleFree`/`Lifts`/`Letter6`); the statement text is frozen.

## What it says
`xcLS1_tStair d M N P` (Tools) is the `squarePaste` staircase of G4's six bricks on the segment `W39 ≫ C7 ≅ C0 ≫ W45`, `xcLS1_tCell d` (Defs) the transport of
the sink along the hole-word station `xcLS1_HWZ` read backwards, with its unit removal, between the bridges. Letter 3 carries the sink from station 3 to
station 2: G4's brick is the transport-and-erase square of the hole-word letter `xcLS1_tL3` (`squarePaste (Word.transport F L) (Word.eraseNat L)`, inverted),
between the pair-grouping bookkeeping `rebr (G3 ⬝ AIn3) (AIn2 ⬝ L3σ)`, the sink forms `xcLS1_tσ3`, `xcLS1_tσ2`, the fired bookkeeping
`rebr (L3.erase) F3` and the merges into G4's sinks (the station data: `XiCoreL_S1Transport.Letters`).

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
/-- **Letter 3 (`s4^Z`, Z)**: G4's brick is the transport-and-erase of the hole-word letter between the bridges. -/
theorem xcLS1_tLet3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    tlComp₂₂ A (g1eBSinkZAcross2 d M N P) =
      whiskerLeftIso _ (xcLS1_tM3 d).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tG3 d) (xcLS1_tAIn3w d)) (Word.comp (xcLS1_tAIn2w d) (xcLS1_tL3σ d)) (xcLS1_tLet3_br d)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tσ3 d).symm ≪≫
        (squarePaste (Word.transport d.coevDual (xcLS1_tL3 d))
          (Word.eraseNat (xcLS1_tL3 d) (xcLS1_tL3_proper d) (xcLS1_tL3_holes d))).symm ≪≫
        whiskerRightIso (xcLS1_tσ2 d) _ ≪≫
        whiskerLeftIso _ (rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (xcLS1_tF3 d) (xcLS1_tLet3_brE d))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tM2 d) _ := by
  -- the Z shape at letter 3's data, as the skeleton with the identity start merge
  have hZ := (xcLS1_t_Z_sq d.dual (xcLS1_t3_Ew d) (xcLS1_t3_E'w d) d.coevDual (Obj.hom d.coevDual (xcLS1_t3_Zh d)) (Obj.hom d.coevDual (xcLS1_t3_Th d))
      (Obj.hom d.coevDual (xcLS1_t3_Znh d)) (Obj.hom d.coevDual (xcLS1_t3_Zn'h d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d))
      (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Znh d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Zn'h d))).trans
    (xcLS1_tlift_skel_refl_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  show tlComp₂₂ A (sinkAcrossZF d.coevDual (xcLS1_t3_Z d).eval d.dual (xcLS1_t3_T d).eval (xcLS1_t3_Ew d).eval (xcLS1_t3_E'w d).eval) = _
  erw [hZ]
  erw [xcLS1_tlift_skel_tlComp₂₂]
  -- the station's chain as the skeleton with the station letter's data, reshaped to the template's
  have hR := xcLS1_t3_skel_reshape _ _ _ (xcLS1_tM3 d) _ _
    (rebr (Word.comp (xcLS1_tG3 d) (xcLS1_tAIn3w d)) (Word.comp (xcLS1_tAIn2w d) (xcLS1_tL3σ d)) (xcLS1_tLet3_br d)) _ _ (xcLS1_tσ3 d) _ _ _ _
    (Word.transport d.coevDual (xcLS1_tL3 d)) (Word.eraseNat (xcLS1_tL3 d) (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) _ (xcLS1_tσ2 d) _
    (rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (xcLS1_tF3 d) (xcLS1_tLet3_brE d)) (xcLS1_tM2 d)
    (tlComp₂₂ A (xcLS1_t3_𝕋 d)) (tlComp₂₂ A (xcLS1_t3_𝔼 d)) _ _ (xcLS1_t3_SP d)
  unfold xcLS1_tlift_skel at hR
  erw [hR]
  erw [xcLS1_t3_kappa d, xcLS1_t3_rE_lift d]
  unfold xcLS1_tlift_skel
  erw [xcLS1_t3_Mend, xcLS1_t3_σend, xcLS1_t3_σstart, xcLS1_t3_Mstart]
  rfl

end

end TwoDualizableData

end Cattrace
