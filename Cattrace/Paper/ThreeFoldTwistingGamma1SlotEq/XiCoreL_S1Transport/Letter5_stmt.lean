import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_stmt

/-! # `XiCoreL_S1Transport.Letter5_stmt`: letter 5 (`s6^Z`, W) of the transport (T) — statement

STATEMENT MODULE (G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5_stmt`; one `sorry`,
`xcLS1_tLet5`; helpers `xcLS1_t`; owner: a taker (W shape, first instance)). The taker replaces only the `sorry` (helpers above the theorem, or in a helper module
`…S1Transport.Letter5` importing `Letters` + `Tools`/`HoleFree`/`Lifts`/`Letter6`); the statement text is frozen.

## What it says
`xcLS1_tStair d M N P` (Tools) is the `squarePaste` staircase of G4's six bricks on the segment `W39 ≫ C7 ≅ C0 ≫ W45`, `xcLS1_tCell d` (Defs) the transport of
the sink along the hole-word station `xcLS1_HWZ` read backwards, with its unit removal, between the bridges. Letter 5 carries the sink from station 5 to
station 4: G4's brick is the transport-and-erase square of the hole-word letter `xcLS1_tL5` (`squarePaste (Word.transport F L) (Word.eraseNat L)`, inverted),
between the pair-grouping bookkeeping `rebr (G5 ⬝ AIn5) (AIn4 ⬝ L5σ)`, the sink forms `xcLS1_tσ5`, `xcLS1_tσ4`, the fired bookkeeping
`rebr (L5.erase) F5` and the merges into G4's sinks (the station data: `XiCoreL_S1Transport.Letters`).

## Route
G4's brick is `sinkAcrossW d Z₁ Z₂ W T` (BricksB) = `(compNat (compNat (compNat sinkAcrossB1 (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (c7SinkOn d W) (𝟙 T)))
(whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (c7SinkOn d W)) (𝟙 T))) (compNat (assocNat (c7SinkOn d W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) sinkAcrossB7)).symm`, the bundle
`A ⊗ (A* ⊗ W)` with the sink on it `c7SinkOn d W = a•_{A,A*,W} ⊙ (F ⊗ U_W) ⊙ L_W`. The hole-word letter has the bundle `(u ⊗ W)`: nest `a•(u,W,T)` under the
prefix, `a•(Z₂,(u W),T)`, `a•(Z₁,(Z₂ (u W)),T)`, `a•(Z₁,Z₂,(u W)) ▷ T`, then `b((Z₁ Z₂),(u W)) ▷ T`, then unnest `a(u,W,(Z₁ Z₂)) ▷ T`, `a(u,(W (Z₁ Z₂)),T)`,
`u ◁ a(W,(Z₁ Z₂),T)`, `u ◁ W ◁ a(Z₁,Z₂,T)` (`xcLS1_tLk`, Tools; reshape it first to a G4-shaped hole-word by `xcLS1_t_squarePaste_rebr`, Letter6, if convenient).
Its transport is the pasting of the `assocInvNat`/`braidNat`/`assocNat` squares at `(…, F ⊗ U_W, …)`, its unit removal the pasting of the
`assocInvENat`/`braidENat`/`assocENat` squares at `ε` (the lone hole first in `a•(u,W,T)`: the 2-unitor `Word.eraseTriL`; elsewhere `braidNat (U) ((U_I ⊗ U_W) ⊙ L_W)`-type).
Split G4's core squares by `assocInvNat_comp`/`braidNat_comp`/`assocNat_comp` at `c7SinkOn = a• ⊙ (F ⊗ U) ⊙ L`: the `a•`-squares and the bundle
re-bracketing `(A ⊗ A*) ⊗ W ↔ A ⊗ (A* ⊗ W)` are bookkeeping (Jump's and Tools' `*_eq_rebr`, folded into the statement's `rebr`s by `rebr_trans`/`rebr_compL/compR`),
the `(F ⊗ U_W)`-squares are the transport letters, the `L_W`-squares the erase letters (`braidNat (U) (U_I ⊗ U_W ⊙ L_W)` vs `braidNat (U) L_W`: `braidNat_comp`
+ the unit square); the end cells `sinkAcrossB1/B7` are `sinkRegroup` (pentagon + `assocInvNat F (U) (U)` + `leftTwoUnitorAssocInv` = the nesting letter's
transport and 2-unitor erase squares) with the sink forms. Idle arguments `T.hom F` vs `U_T`: `Obj.homIdIso`, `assocInvNat_natural_third`;
`sinkAcrossWg_eq_core` (BrickSlideNat) gives the core as `srcAcrossCore`. Keep the letters abstract (`compNat`/`IsModif`: `compNat_conj_*`, `compNat_sandwich`,
`compNat_unitSwap`, `IsModif.compNatPaste`).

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
/-- **Letter 5 (`s6^Z`, W)**: G4's brick is the transport-and-erase of the hole-word letter between the bridges. -/
theorem xcLS1_tLet5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSinkWAcross4 d M N P =
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tG5 d) (xcLS1_tAIn5w d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d)) (xcLS1_tLet5_br d)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tσ5 d).symm ≪≫
        (squarePaste (Word.transport d.coevDual (xcLS1_tL5 d))
          (Word.eraseNat (xcLS1_tL5 d) (xcLS1_tL5_proper d) (xcLS1_tL5_holes d))).symm ≪≫
        whiskerRightIso (xcLS1_tσ4 d) _ ≪≫
        whiskerLeftIso _ (rebr ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) (xcLS1_tF5 d) (xcLS1_tLet5_brE d))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tM4 d) _ := by
  have h := xcLS1_t_W_sq (T := xcLS1_t5_T d) A d.dual A d.coevDual (xcLS1_t5_e d) (xcLS1_t5_ι d)
  show sinkAcrossWg d.coevDual A d.dual A (xcLS1_t5_T d).eval = _
  rw [h, xcLS1_t5_sq_reshape]
  erw [xcLS1_t5_conj_mid, xcLS1_t5_conj_outer]
  rw [xcLS1_t5_fold_front, xcLS1_t5_fold_front_wl, xcLS1_t5_fold_back]
  rfl

end

end TwoDualizableData

end Cattrace
