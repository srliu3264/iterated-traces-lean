import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Words
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Skel

/-! # `XiCoreL_S1UnitSide.Rebr`: the kappa identity and the fired identity of the unit side (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). The pair-grouping squares of G4's bricks `s2 … s7`
(`slotKappaInv`) are bookkeeping cells (`Tools.xcLS1_t_assocInvNatR_eq_rebr`, as in Letter4), so their right-nested pasting with the slide's
bookkeeping `xcLS1_uRfin⁻¹` is ONE bookkeeping cell, that of G4's word 50 with its sink associator against the station in G4's shape on the
ten strands (`xcLS1_u_kappa_stair`; `xcLS1_u_sp_rebr`); the cell's pair-grouping `rebr` followed by the reshaping `rebr` is the same cell
(`xcLS1_u_kappa_cell`, `rebr_compL`, `rebr_trans`): the kappa identity `xcLS1_u_hκ`. On the fired side the staircase leaves the bookkeeping
of the erased slide word to the identity and the left unitor (`xcLS1_urEg`), which is the bookkeeping cell of the erased station in G4's
shape against G4's word 45 (`xcLS1_u_fired_stair`; `rebr_compR`, `leftUnitor_eq_rebr`): the fired identity `xcLS1_u_hE`. Footprint: the
bookkeeping node (`rebr`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The pair-grouping squares of the bricks as bookkeeping cells (`Cell.assocInvNatR`) -/

theorem xcLS1_u_kappa₂ (d : TwoDualizableData A) : slotKappaInv A d.dual (xcLS1_tF1 d).eval =
    rebr (Word.comp (xcLS1_uF d (xcLS1_tF1 d)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _))
      (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _) (xcLS1_uG d (xcLS1_tF1 d)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF1 d) _

theorem xcLS1_u_kappa₃ (d : TwoDualizableData A) : slotKappaInv A d.dual (xcLS1_tF2 d).eval =
    rebr (Word.comp (xcLS1_uF d (xcLS1_tF2 d)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _))
      (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _) (xcLS1_uG d (xcLS1_tF2 d)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF2 d) _

theorem xcLS1_u_kappa₄ (d : TwoDualizableData A) : slotKappaInv A d.dual (xcLS1_tF3 d).eval =
    rebr (Word.comp (xcLS1_uF d (xcLS1_tF3 d)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _))
      (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _) (xcLS1_uG d (xcLS1_tF3 d)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF3 d) _

theorem xcLS1_u_kappa₅ (d : TwoDualizableData A) : slotKappaInv A d.dual (xcLS1_tF4 d).eval =
    rebr (Word.comp (xcLS1_uF d (xcLS1_tF4 d)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _))
      (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _) (xcLS1_uG d (xcLS1_tF4 d)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF4 d) _

theorem xcLS1_u_kappa₆ (d : TwoDualizableData A) : slotKappaInv A d.dual (xcLS1_tF5 d).eval =
    rebr (Word.comp (xcLS1_uF d (xcLS1_tF5 d)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _))
      (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _) (xcLS1_uG d (xcLS1_tF5 d)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF5 d) _

theorem xcLS1_u_kappa₇ (d : TwoDualizableData A) : slotKappaInv A d.dual (xcLS1_tE7 d) =
    rebr (Word.comp (xcLS1_uF d (xcLS1_tF6 d)) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _))
      (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) _) (xcLS1_uG d (xcLS1_tF6 d)))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) :=
  xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF6 d) _

/-! ### The kappa identity -/

/-- The pasted pair-grouping bookkeeping of the staircase: the slide's (`xcLS1_uRfin⁻¹`) then the bricks' `κ⁻`, right-nested. -/
abbrev xcLS1_uκ (d : TwoDualizableData A) :=
  squarePaste (xcLS1_uRfin d).symm (squarePaste (slotKappaInv A d.dual (xcLS1_tF1 d).eval)
    (squarePaste (slotKappaInv A d.dual (xcLS1_tF2 d).eval) (squarePaste (slotKappaInv A d.dual (xcLS1_tF3 d).eval)
      (squarePaste (slotKappaInv A d.dual (xcLS1_tF4 d).eval) (squarePaste (slotKappaInv A d.dual (xcLS1_tF5 d).eval)
        (slotKappaInv A d.dual (xcLS1_tE7 d)))))))

/-- The pasted pair-grouping bookkeeping of the staircase is ONE bookkeeping cell: G4's word 50 with its sink associator against the
station in G4's shape on the ten strands with the sink's associator in front. -/
theorem xcLS1_u_kappa_stair (d : TwoDualizableData A) :
    xcLS1_uκ d = rebr (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_uRσ d)) (xcLS1_uR_brK d) := by
  unfold xcLS1_uκ xcLS1_uRfin
  erw [xcLS1_u_kappa₂, xcLS1_u_kappa₃, xcLS1_u_kappa₄, xcLS1_u_kappa₅, xcLS1_u_kappa₆, xcLS1_u_kappa₇, rebr_symm]
  erw [xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr, xcLS1_u_sp_rebr]
  rfl

/-- The cell's pair-grouping `rebr`, followed by the reshaping `rebr` of the station to G4's shape on the ten strands, is the same cell. -/
theorem xcLS1_u_kappa_cell (d : TwoDualizableData A) :
    (rebr (Word.comp (xcLS1_tAIn d) (xcLS1_tHWPiσ d)) (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (xcLS1_tBr50 d)).symm ≪≫
        whiskerLeftIso (xcLS1_tAIn d).eval (rebr (xcLS1_tHWPiσ d) (xcLS1_uRσ d) (xcLS1_uR_brσ d)) =
      rebr (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_uRσ d)) (xcLS1_uR_brK d) := by
  erw [rebr_symm, ← rebr_compL (xcLS1_tAIn d) _ _ (xcLS1_uR_brσ d) (braids_compL (xcLS1_tAIn d) (xcLS1_uR_brσ d)), rebr_trans]
  rfl

/-- **The kappa identity** of the assembly. -/
theorem xcLS1_u_hκ (d : TwoDualizableData A) :
    (rebr (Word.comp (xcLS1_tAIn d) (xcLS1_tHWPiσ d)) (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (xcLS1_tBr50 d)).symm ≪≫
        whiskerLeftIso (xcLS1_tAIn d).eval (rebr (xcLS1_tHWPiσ d) (xcLS1_uRσ d) (xcLS1_uR_brσ d)) = xcLS1_uκ d := by
  erw [xcLS1_u_kappa_cell, xcLS1_u_kappa_stair]

/-! ### The fired identity -/

/-- The fired bookkeeping the staircase leaves: the erased slide word to the identity, then the left unitor. -/
abbrev xcLS1_urEg (d : TwoDualizableData A) :=
  whiskerRightIso (xcLS1_uMeId d).symm (xcLS1_tW45 d).eval ≪≫ λ_ (xcLS1_tW45 d).eval

/-- The staircase's fired bookkeeping is the bookkeeping cell of the erased station in G4's shape against G4's fired word 45. -/
theorem xcLS1_u_fired_stair (d : TwoDualizableData A) :
    xcLS1_urEg d = rebr (xcLS1_uRe d) (xcLS1_tW45 d) (xcLS1_uRe_br45 d) := by
  have h1 : ((Word.id _).comp (xcLS1_tW45 d)).braids = (xcLS1_tW45 d).braids := by
    simp only [Word.braids, Word.braidsAux, List.nil_append]
  unfold xcLS1_urEg
  erw [rebr_symm, ← rebr_compR (xcLS1_uMe d) (Word.id _) (xcLS1_tW45 d) (xcLS1_uM_brE d).symm
    (braids_compR (xcLS1_uM_brE d).symm (xcLS1_tW45 d)), leftUnitor_eq_rebr (xcLS1_tW45 d) h1, rebr_trans]
  rfl

/-- **The fired identity** of the assembly: the reshaping `rebr` of the erased station followed by the staircase's fired bookkeeping is the
cell's fired `rebr`. -/
theorem xcLS1_u_hE (d : TwoDualizableData A) :
    rebr (xcLS1_feHWPie d) (xcLS1_uRe d) (xcLS1_uR_brE d) ≪≫ xcLS1_urEg d =
      (rebr (xcLS1_tW45 d) (xcLS1_feHWPie d) (xcLS1_tBr45' d)).symm := by
  erw [xcLS1_u_fired_stair, rebr_trans, rebr_symm]
  rfl

end

end TwoDualizableData

end Cattrace
