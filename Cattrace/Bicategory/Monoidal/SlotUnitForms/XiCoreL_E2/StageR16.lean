import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiShuffles

/-! # `XiCoreL_E2` stage `xcLE2_j16` (ten side): icbk R2 v -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
set_option linter.unusedSimpArgs false in
theorem xcLE2_j16 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd114 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW ((Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))) (xcLE2_wd15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd114, xcLE2_wd15,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd152 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd151 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))
      (xcLE2_wd153 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd113, xcLE2_wd151, xcLE2_wd153, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd152 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd156 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd155 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.assocInv X₃ X₁₀ X₄)) (xcLE2_wd157
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd152, xcLE2_wd155, xcLE2_wd157, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd156 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd158 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd159 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.braid X₃ X₁₀).whiskerR X₄).comp
      (Word.assoc X₁₀ X₃ X₄))) (xcLE2_wd18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd156, xcLE2_wd159, xcLE2_wd18, Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd158 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd146 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd123 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (hexSVar₁W X₃ X₄ X₁₀).symm) (xcLE2_wd147 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp
      only [xcLE2_wd158, xcLE2_wd123, xcLE2_wd147, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd146 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexRVar₁W (X₃.tensor X₄) X₉ X₁₀).symm)))))) (xcLE2_wd24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd146,
      xcLE2_wd23, xcLE2_wd24, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (((Word.assocInv X₃ X₄ (X₉.tensor X₁₀)).comp (Word.braid (X₃.tensor
      X₄) (X₉.tensor X₁₀))).comp (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))) (xcLE2_wd27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd22, xcLE2_wd26, xcLE2_wd27,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      ((Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂))))) (((Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))).comp (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄))))) (xcLE2_wd30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd25, xcLE2_wd29, xcLE2_wd30, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, Word.braids, Word.braidsAux,
      Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) =
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd114 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW ((Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))) (xcLE2_wd15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd114, xcLE2_wd15,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd152 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd151 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))
      (xcLE2_wd153 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd113, xcLE2_wd151, xcLE2_wd153, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd152 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd158 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd159 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.braid X₃ X₁₀).whiskerR X₄).comp
      (Word.assoc X₁₀ X₃ X₄))) (xcLE2_wd18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd152, xcLE2_wd159, xcLE2_wd18, Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd158 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd146 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd123 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (hexSVar₁W X₃ X₄ X₁₀).symm) (xcLE2_wd147 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp
      only [xcLE2_wd158, xcLE2_wd123, xcLE2_wd147, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd146 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexRVar₁W (X₃.tensor X₄) X₉ X₁₀).symm)))))) (xcLE2_wd24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd146,
      xcLE2_wd23, xcLE2_wd24, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (((Word.assocInv X₃ X₄ (X₉.tensor X₁₀)).comp (Word.braid (X₃.tensor
      X₄) (X₉.tensor X₁₀))).comp (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))) (xcLE2_wd27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd22, xcLE2_wd26, xcLE2_wd27,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      ((Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂))))) (((Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))).comp (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄))))) (xcLE2_wd30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd25, xcLE2_wd29, xcLE2_wd30, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, Word.braids, Word.braidsAux,
      Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  ext
  simp only [xcLE2_wd0, xcLE2_wd15, xcLE2_wd18, xcLE2_wd22, xcLE2_wd23, xcLE2_wd24, xcLE2_wd25, xcLE2_wd26, xcLE2_wd27, xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, xcLE2_wd113, xcLE2_wd114, xcLE2_wd123, xcLE2_wd146, xcLE2_wd147, xcLE2_wd151, xcLE2_wd152, xcLE2_wd153, xcLE2_wd155, xcLE2_wd156, xcLE2_wd157, xcLE2_wd158, xcLE2_wd159, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  -- step: icbk R2 v
  have hB : icW (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.assocInv X₃ X₁₀ X₄) = rebr (icTgt
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.assocInv X₃ X₁₀ X₄)) (icSrc (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.assocInv X₃ X₁₀ X₄)) (by simp only [Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
    rw [rebr_eq_cell (Cell.interchange (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.assocInv
      X₃ X₁₀ X₄) (Or.inr (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])))]
    simp only [Cell.eval]
  erw [hB, ctxIso_rebr]
  try clear hB
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

end TwoDualizableData

end Cattrace
