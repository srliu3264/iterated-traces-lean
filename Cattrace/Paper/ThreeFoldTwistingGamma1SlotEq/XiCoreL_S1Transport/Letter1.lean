import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter1Sq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter4

/-! # `XiCoreL_S1Transport.Letter1`: letter 1 (`s2^Z`, Z shape under the prefix strands `A A*`) — the helpers of the assembly

G1 worker (D1 taker), 2026-10-27. Prefix `xcLS1_tL1`. No `sorry`. Module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter1`.
`xcLS1_tLet1` (Letter1_stmt) is the generic Z shape `xcLS1_t_Z_sq` (Shapes_stmt) at the inner data `W = A`, `Z = A A*`, `T = A* A* A`,
`E = a•_{A,A*,A⊗T}`, `E' = a_{A,A*,T}` (`Letter1Words`), lifted under the prefix strands `A` and `A*` by a3502's `Lift`
(`xcLS1_tlift_skel_refl_start`, `xcLS1_tlift_skel_tlComp₂₂` twice: the brick is `tlComp₂₂ A (tlComp₂₂ A* ·)` of the generic one), then
reshaped from the six-letter template to the station's nine-letter word as for letters 2 and 5 (`Letter1Sq`, the conjugation lemmas of
`Letter5`). This module holds the identifications of the lifted pieces with the station's data:
* `xcLS1_tL1_fold_front`/`_wl`/`_back`: the statement's two `rebr`s through the G4-shaped word (`rebr_trans`, `rebr_compL`, `rebr_symm`);
* `xcLS1_tL1_r_lift`, `xcLS1_tL1_rE_lift`: the `rebr`s on the twice-whiskered words are `tlComp₂₂ A (tlComp₂₂ A* ·)` / `tlWhisk A (tlWhisk A* ·)`
  of the generic ones (`xcLS1_tlift_rebr_comp_whiskerL`, `rebr_whiskerL`, each twice);
* `xcLS1_tL1_Mstart`: the lifted start merge (the identity merge at depth 0, twice whiskered) is the station's `xcLS1_tM0` (`tlWhisk_refl`);
  the lifted end merge and the two sink forms are the station's `xcLS1_tM1`, `xcLS1_tσ1`, `xcLS1_tσ0` by definition (`tensorLeftComp ≪≫ tlIso`),
  which the final `rfl` of the assembly sees;
* `xcLS1_tL1_front`, `xcLS1_tL1_back`, `xcLS1_tL1_sq_lifted`: the folds and lifts combined, one rewrite each on the assembled goal.
The assembly is the proof of `xcLS1_tLet1` in `Letter1_stmt` (a helper must not restate the frozen statement). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The folds -/

theorem xcLS1_tL1_fold_front (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d)) (xcLS1_tLet1_br d) =
      rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1gσ d))
          ((xcLS1_tLet1_br d).trans (braids_compL (xcLS1_tAIn0w d) (xcLS1_tL1_br_σ d).symm)) ≪≫
        rebr (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1gσ d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d))
          (braids_compL (xcLS1_tAIn0w d) (xcLS1_tL1_br_σ d)) :=
  (rebr_trans _ _ _ _ _).symm

theorem xcLS1_tL1_fold_front_wl (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1gσ d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d))
        (braids_compL (xcLS1_tAIn0w d) (xcLS1_tL1_br_σ d)) =
      whiskerLeftIso (xcLS1_tAIn0w d).eval (rebr (xcLS1_tL1gσ d) (xcLS1_tL1σ d) (xcLS1_tL1_br_σ d)) :=
  rebr_compL _ _ _ _ _

theorem xcLS1_tL1_fold_back (d : TwoDualizableData A) :
    rebr ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (xcLS1_tF1 d) (xcLS1_tLet1_brE d) =
      (rebr ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)) ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d))
          (xcLS1_tL1_br_erase d)).symm ≪≫
        rebr ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)) (xcLS1_tF1 d) ((xcLS1_tL1_br_erase d).trans (xcLS1_tLet1_brE d)) := by
  rw [rebr_symm]; exact (rebr_trans _ _ _ _ _).symm

/-! ### The lifted pieces are the station's -/

/-- The pair-grouping `rebr` on the twice-whiskered words is `tlComp₂₂ A (tlComp₂₂ A* ·)` of the generic one. -/
theorem xcLS1_tL1_r_lift (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1gσ d))
        ((xcLS1_tLet1_br d).trans (braids_compL (xcLS1_tAIn0w d) (xcLS1_tL1_br_σ d).symm)) =
      tlComp₂₂ A (tlComp₂₂ d.dual (rebr
        (Word.comp (xcLS1_tZcross A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))
          (xcLS1_tZAIn₁ A d.dual A (xcLS1_tL1_Zn' d)))
        (Word.comp (xcLS1_tZAIn₀ A d.dual (xcLS1_tL1_Zn d))
          (xcLS1_tZtplσ A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d)))
        (xcLS1_tZ_br A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d)))) :=
  by
  erw [xcLS1_t_tlComp₂₂_rebr (Obj.atom d.dual) _ _ _ _ _
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    xcLS1_t_tlComp₂₂_rebr (Obj.atom A) _ _ _ _ _
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
  rfl

/-- The fired `rebr` on the twice-whiskered words is `tlWhisk A (tlWhisk A* ·)` of the generic one. -/
theorem xcLS1_tL1_rE_lift (d : TwoDualizableData A) :
    rebr ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)) (xcLS1_tF1 d) ((xcLS1_tL1_br_erase d).trans (xcLS1_tLet1_brE d)) =
      tlWhisk A (tlWhisk d.dual (rebr
        (xcLS1_tZtplE A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))
        (xcLS1_tZcross' A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))
        (xcLS1_tZ_brE A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d)))) :=
  by
  show _ = tlIso A (tlIso d.dual _)
  erw [← rebr_whiskerL (Obj.atom d.dual) _ _ _
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]),
    ← rebr_whiskerL (Obj.atom A) _ _ _
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil])]
  rfl

/-- The lifted start merge is the station's `xcLS1_tM0` (the identity merge at depth 0, twice whiskered; the pieces spelled as the two lifts
`xcLS1_tlift_skel_tlComp₂₂` leave them, so that `rw` finds them). -/
theorem xcLS1_tL1_Mstart (d : TwoDualizableData A) :
    tensorLeftComp A (𝟙 d.dual ⊗ₘ (xcLS1_tZAIn₀ A d.dual (xcLS1_tL1_Zn d)).eval)
        (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tL1_Zn d).eval) ≫ lunit (xcLS1_tL1_Zn d).eval)) ≪≫
      tlWhisk A (tensorLeftComp d.dual (xcLS1_tZAIn₀ A d.dual (xcLS1_tL1_Zn d)).eval
          ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tL1_Zn d).eval) ≫ lunit (xcLS1_tL1_Zn d).eval) ≪≫
        tlWhisk d.dual (Iso.refl ((xcLS1_tZAIn₀ A d.dual (xcLS1_tL1_Zn d)).eval ≫
          ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tL1_Zn d).eval) ≫ lunit (xcLS1_tL1_Zn d).eval)))) = xcLS1_tM0 d := by
  rw [tlWhisk_refl, Iso.trans_refl]; rfl

/-! ### The combined steps of the assembly (one rewrite each on the big goal) -/

/-- The statement's pair-grouping `rebr`: the lifted generic one followed by the reshaping `rebr` under the pair-grouping associator. -/
theorem xcLS1_tL1_front (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)) (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d)) (xcLS1_tLet1_br d) =
      tlComp₂₂ A (tlComp₂₂ d.dual (rebr
        (Word.comp (xcLS1_tZcross A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))
          (xcLS1_tZAIn₁ A d.dual A (xcLS1_tL1_Zn' d)))
        (Word.comp (xcLS1_tZAIn₀ A d.dual (xcLS1_tL1_Zn d))
          (xcLS1_tZtplσ A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d)))
        (xcLS1_tZ_br A d.dual A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d)))) ≪≫
      whiskerLeftIso (xcLS1_tAIn0w d).eval (rebr (xcLS1_tL1gσ d) (xcLS1_tL1σ d) (xcLS1_tL1_br_σ d)) := by
  rw [xcLS1_tL1_fold_front, xcLS1_tL1_fold_front_wl, xcLS1_tL1_r_lift]; rfl

/-- The statement's fired `rebr`: the reshaping `rebr` (inverted) followed by the lifted generic fired `rebr`. -/
theorem xcLS1_tL1_back (d : TwoDualizableData A) :
    rebr ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) (xcLS1_tF1 d) (xcLS1_tLet1_brE d) =
      (rebr ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)) ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d))
          (xcLS1_tL1_br_erase d)).symm ≪≫
        tlWhisk A (tlWhisk d.dual (rebr
          (xcLS1_tZtplE A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))
          (xcLS1_tZcross' A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d))
          (xcLS1_tZ_brE A (xcLS1_tL1_Z d) (xcLS1_tL1_T d) (xcLS1_tL1_Zn d) (xcLS1_tL1_Zn' d) (xcLS1_tL1_Ew d) (xcLS1_tL1_E'w d)))) := by
  rw [xcLS1_tL1_fold_back, xcLS1_tL1_rE_lift]; rfl

/-- The twice-lifted generic square is the station letter's square conjugated by the two reshaping `rebr`s
(`xcLS1_tlift_squarePaste_whiskerNatLeft`, `tlComp₂₂_eq_whiskerNatLeft`, `xcLS1_tL1_sq_reshape`). -/
theorem xcLS1_tL1_sq_lifted (d : TwoDualizableData A) :
    squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (xcLS1_tL1_𝕋 d))) (tlComp₂₂ A (tlComp₂₂ d.dual (xcLS1_tL1_𝔼 d))) =
      whiskerLeftIso (Obj.hom d.coevDual (xcLS1_tL1g d).src ≫ Obj.eraseHom (xcLS1_tL1g d).src)
          (rebr ((xcLS1_tL1g d).erase (xcLS1_tL1g_proper d) (xcLS1_tL1g_holes d)) ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d))
            (xcLS1_tL1_br_erase d)) ≪≫
        squarePaste (Word.transport d.coevDual (xcLS1_tL1 d)) (Word.eraseNat (xcLS1_tL1 d) (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)) ≪≫
        whiskerRightIso (rebr (xcLS1_tL1gσ d) (xcLS1_tL1σ d) (xcLS1_tL1_br_σ d)).symm
          (Obj.hom d.coevDual (xcLS1_tL1g d).tgt ≫ Obj.eraseHom (xcLS1_tL1g d).tgt) := by
  rw [← xcLS1_tlift_squarePaste_whiskerNatLeft A, tlComp₂₂_eq_whiskerNatLeft d.dual (xcLS1_tL1_𝕋 d),
    tlComp₂₂_eq_whiskerNatLeft d.dual (xcLS1_tL1_𝔼 d), xcLS1_tL1_sq_reshape]


end

end TwoDualizableData

end Cattrace
