import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_stmt

/-! # `XiCoreL_S1Transport.Letter2_stmt`: letter 2 (`s3^Z`, W) of the transport (T) — statement

STATEMENT MODULE (G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter2_stmt`; one `sorry`,
`xcLS1_tLet2`; helpers `xcLS1_t`; owner: a taker (twin of letter 5 under `tlComp₂₂ A`)). The taker replaces only the `sorry` (helpers above the theorem, or in a helper module
`…S1Transport.Letter2` importing `Letters` + `Tools`/`HoleFree`/`Lifts`/`Letter6`); the statement text is frozen.

## What it says
`xcLS1_tStair d M N P` (Tools) is the `squarePaste` staircase of G4's six bricks on the segment `W39 ≫ C7 ≅ C0 ≫ W45`, `xcLS1_tCell d` (Defs) the transport of
the sink along the hole-word station `xcLS1_HWZ` read backwards, with its unit removal, between the bridges. Letter 2 carries the sink from station 2 to
station 1: G4's brick is the transport-and-erase square of the hole-word letter `xcLS1_tL2` (`squarePaste (Word.transport F L) (Word.eraseNat L)`, inverted),
between the pair-grouping bookkeeping `rebr (G2 ⬝ AIn2) (AIn1 ⬝ L2σ)`, the sink forms `xcLS1_tσ2`, `xcLS1_tσ1`, the fired bookkeeping
`rebr (L2.erase) F2` and the merges into G4's sinks (the station data: `XiCoreL_S1Transport.Letters`).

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
/-- **Letter 2 (`s3^Z`, W)**: G4's brick is the transport-and-erase of the hole-word letter between the bridges. -/
theorem xcLS1_tLet2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    tlComp₂₂ A (g1eBSinkWAcross1 d M N P) =
      whiskerLeftIso _ (xcLS1_tM2 d).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (rebr (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d)) (xcLS1_tLet2_br d)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tσ2 d).symm ≪≫
        (squarePaste (Word.transport d.coevDual (xcLS1_tL2 d))
          (Word.eraseNat (xcLS1_tL2 d) (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))).symm ≪≫
        whiskerRightIso (xcLS1_tσ1 d) _ ≪≫
        whiskerLeftIso _ (rebr ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (xcLS1_tF2 d) (xcLS1_tLet2_brE d))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tM1 d) _ := by
  have h := (xcLS1_t_W_sq (T := xcLS1_t2_T d) d.dual A A d.coevDual (xcLS1_t2_e d) (xcLS1_t2_ι d)).trans
    (xcLS1_tlift_skel_refl_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  show tlComp₂₂ A (sinkAcrossWg d.coevDual d.dual A A (xcLS1_t2_T d).eval) = _
  rw [h]
  erw [xcLS1_tlift_skel_tlComp₂₂]
  unfold xcLS1_tlift_skel
  have e := (xcLS1_tlift_squarePaste_whiskerNatLeft A (xcLS1_tW𝕋 d.dual A A (T := xcLS1_t2_T d) d.coevDual (xcLS1_t2_e d))
    (xcLS1_tW𝔼 d.dual A A (T := xcLS1_t2_T d) (xcLS1_t2_e d))).symm
  erw [e, xcLS1_t2_sq_reshape]
  erw [xcLS1_t5_conj_mid, xcLS1_t5_conj_outer]
  rw [xcLS1_t2_fold_front, xcLS1_t2_fold_front_wl, xcLS1_t2_fold_back, xcLS1_t2_r_lift, xcLS1_t2_rE_lift]
  erw [xcLS1_t2_Mend, xcLS1_t2_σend, xcLS1_t2_σstart, xcLS1_t2_Mstart]
  rfl

end

end TwoDualizableData

end Cattrace
