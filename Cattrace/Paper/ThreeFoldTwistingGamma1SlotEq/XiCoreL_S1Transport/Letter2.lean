import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter2Sq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift

/-! # `XiCoreL_S1Transport.Letter2`: letter 2 (`s3^Z`, W shape under the prefix strand `A`) — the helpers of the assembly

G3 worker af404, 2026-10-27. Prefix `xcLS1_t2_`. No `sorry`. Module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter2`.

`xcLS1_tLet2` (Letter2_stmt) is the generic W shape `xcLS1_t_W_sq` (Shapes_stmt) at the inner data `Z₁ Z₂ = A* A`, `W = A`, rest `A* A* A* A`,
lifted under the prefix strand `A` by a3502's `Lift` (`xcLS1_tlift_skel_refl_end`, `xcLS1_tlift_skel_tlComp₂₂`: the brick is `tlComp₂₂ A` of the
generic one, and `tlComp₂₂ A` distributes over the letter shape), then reshaped from the 7-letter template to the station's 9-letter word as for
letter 5 (`Letter2Sq`, the conjugation lemmas of `Letter5`). This module holds the identifications of the lifted pieces with the station's data:
* `xcLS1_t2_fold_front`/`_wl`/`_back`: the statement's two `rebr`s through the G4-shaped word (`rebr_trans`, `rebr_compL`, `rebr_symm`);
* `xcLS1_t2_r_lift`, `xcLS1_t2_rE_lift`: the `rebr`s on the whiskered words are `tlComp₂₂ A` / `tlWhisk A` of the generic ones
  (`xcLS1_tlift_rebr_comp_whiskerL`, `rebr_whiskerL`);
* `xcLS1_t2_Mend`, `xcLS1_t2_σend`, `xcLS1_t2_σstart`, `xcLS1_t2_Mstart`: the lifted merges and sink forms are the station's `xcLS1_tM2`,
  `xcLS1_tσ2`, `xcLS1_tσ1`, `xcLS1_tM1` (`tensorLeftComp ≪≫ tlIso`, by definition; the end merge is the identity, `tlWhisk_refl`).
The assembly is the proof of `xcLS1_tLet2` in `Letter2_stmt` (a helper must not restate the frozen statement). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The folds -/

theorem xcLS1_t2_fold_front (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d)) (xcLS1_tLet2_br d) =
      rebr (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_t2_L2gσ d))
          ((xcLS1_tLet2_br d).trans (braids_compL (xcLS1_tAIn1w d) (xcLS1_t2_br_σ d).symm)) ≪≫
        rebr (Word.comp (xcLS1_tAIn1w d) (xcLS1_t2_L2gσ d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d))
          (braids_compL (xcLS1_tAIn1w d) (xcLS1_t2_br_σ d)) :=
  (rebr_trans _ _ _ _ _).symm

theorem xcLS1_t2_fold_front_wl (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tAIn1w d) (xcLS1_t2_L2gσ d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d))
        (braids_compL (xcLS1_tAIn1w d) (xcLS1_t2_br_σ d)) =
      whiskerLeftIso (xcLS1_tAIn1w d).eval (rebr (xcLS1_t2_L2gσ d) (xcLS1_tL2σ d) (xcLS1_t2_br_σ d)) :=
  rebr_compL _ _ _ _ _

theorem xcLS1_t2_fold_back (d : TwoDualizableData A) :
    rebr ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)) (xcLS1_tF2 d) (xcLS1_tLet2_brE d) =
      (rebr ((xcLS1_t2_L2g d).erase (xcLS1_t2_L2g_proper d) (xcLS1_t2_L2g_holes d)) ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d))
          (xcLS1_t2_br_erase d)).symm ≪≫
        rebr ((xcLS1_t2_L2g d).erase (xcLS1_t2_L2g_proper d) (xcLS1_t2_L2g_holes d)) (xcLS1_tF2 d) ((xcLS1_t2_br_erase d).trans (xcLS1_tLet2_brE d)) := by
  rw [rebr_symm]; exact (rebr_trans _ _ _ _ _).symm

/-! ### The lifted pieces are the station's -/

/-- The pair-grouping `rebr` on the whiskered words is `tlComp₂₂ A` of the generic one. -/
theorem xcLS1_t2_r_lift (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)) (Word.comp (xcLS1_tAIn1w d) (xcLS1_t2_L2gσ d))
        ((xcLS1_tLet2_br d).trans (braids_compL (xcLS1_tAIn1w d) (xcLS1_t2_br_σ d).symm)) =
      tlComp₂₂ A (rebr (Word.comp (xcLS1_tWcross A d.dual d.dual A A (xcLS1_t2_T d)) (xcLS1_tWAIn₁ A d.dual d.dual A A (xcLS1_t2_T d)))
        (Word.comp (xcLS1_tWAIn₀ A d.dual d.dual A A (xcLS1_t2_T d)) (xcLS1_tWtplσ A d.dual d.dual A A (xcLS1_t2_T d)))
        (xcLS1_tW_br A d.dual d.dual A A (xcLS1_t2_T d))) :=
  xcLS1_tlift_rebr_comp_whiskerL (Obj.atom A) _ _ _ _ _ _

/-- The fired `rebr` on the whiskered words is `tlWhisk A` of the generic one. -/
theorem xcLS1_t2_rE_lift (d : TwoDualizableData A) :
    rebr ((xcLS1_t2_L2g d).erase (xcLS1_t2_L2g_proper d) (xcLS1_t2_L2g_holes d)) (xcLS1_tF2 d) ((xcLS1_t2_br_erase d).trans (xcLS1_tLet2_brE d)) =
      tlWhisk A (rebr (xcLS1_tWtplE d.dual A A (xcLS1_t2_T d)) (xcLS1_tWcross' d.dual A A (xcLS1_t2_T d)) (xcLS1_tW_brE d.dual A A (xcLS1_t2_T d))) :=
  rebr_whiskerL (Obj.atom A) _ _ _ _

/-- The lifted end merge is the identity merge `xcLS1_tM2`. -/
theorem xcLS1_t2_Mend (d : TwoDualizableData A) :
    tensorLeftComp A (xcLS1_tWAIn₁ A d.dual d.dual A A (xcLS1_t2_T d)).eval
        ((d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (xcLS1_t2_T d).eval)))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (xcLS1_t2_T d).eval)))) ≪≫
      tlWhisk A (Iso.refl _) = xcLS1_tM2 d := by
  rw [tlWhisk_refl, Iso.trans_refl]; rfl

/-- The lifted end sink form is the station's `xcLS1_tσ2`. -/
theorem xcLS1_t2_σend (d : TwoDualizableData A) :
    tensorLeftComp A _ _ ≪≫ tlWhisk A (xcLS1_tSinkBr d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ xcLS1_t2_e d)))
        (xcLS1_tιCons A (xcLS1_tιCons d.dual (xcLS1_tιCons A (xcLS1_t2_ι d))))) = xcLS1_tσ2 d := rfl

/-- The lifted start sink form is the station's `xcLS1_tσ1`. -/
theorem xcLS1_t2_σstart (d : TwoDualizableData A) :
    tensorLeftComp A _ _ ≪≫ tlWhisk A (xcLS1_tSinkD2 d.dual A d.coevDual (𝟙 A ⊗ₘ xcLS1_t2_e d) (xcLS1_tιCons A (xcLS1_t2_ι d))) = xcLS1_tσ1 d := rfl

/-- The lifted start merge is the station's `xcLS1_tM1`. -/
theorem xcLS1_t2_Mstart (d : TwoDualizableData A) :
    tensorLeftComp A _ _ ≪≫ tlWhisk A (xcLS1_tWM₀ d.dual A A (T := xcLS1_t2_T d) d.coevDual) = xcLS1_tM1 d := rfl

end
end TwoDualizableData
end Cattrace
