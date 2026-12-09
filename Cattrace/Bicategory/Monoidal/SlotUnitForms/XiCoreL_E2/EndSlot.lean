import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Defs

/-! # `XiCoreL_E2` the slot chain `xcLE2_slot` as an ISO chain between stations (its hom expansion is the head of the derivation). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
set_option linter.unusedSimpArgs false in
theorem xcLE2_i0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : xcLE2_slot X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ =
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁ (tlW
      X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexSVar₁W X₃ X₄ X₉) X₁₀))))))) (xcLE2_wd3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd2, xcLE2_wd3,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀))).symm (xcLE2_wd6
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd1, xcLE2_wd5, xcLE2_wd6, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).symm (xcLE2_wd9
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd4, xcLE2_wd8, xcLE2_wd9, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₉ X₁₀).symm))))))) (xcLE2_wd12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd7, xcLE2_wd11,
      xcLE2_wd12, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).symm (xcLE2_wd15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd10, xcLE2_wd14,
      xcLE2_wd15, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.assocInv X₃ X₁₀ X₄).comp ((Word.braid
      X₃ X₁₀).whiskerR X₄)).comp (Word.assoc X₁₀ X₃ X₄))).symm (xcLE2_wd18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd13, xcLE2_wd17, xcLE2_wd18, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexRVar₁W X₃ X₉ X₁₀).symm X₄))))))) (xcLE2_wd21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd16,
      xcLE2_wd20, xcLE2_wd21, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexSVar₁W X₃ X₄ (X₉.tensor X₁₀)).symm)))))) (xcLE2_wd24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd19,
      xcLE2_wd23, xcLE2_wd24, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (((Word.assocInv X₃ X₄ (X₉.tensor X₁₀)).comp (Word.braid (X₃.tensor
      X₄) (X₉.tensor X₁₀))).comp (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))).symm (xcLE2_wd27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd22, xcLE2_wd26, xcLE2_wd27,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      ((Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂))))) (((Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))).comp (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄))))).symm (xcLE2_wd30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd25, xcLE2_wd29, xcLE2_wd30,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  ext
  simp only [xcLE2_slot, xcLE2_wd0, xcLE2_wd1, xcLE2_wd2, xcLE2_wd3, xcLE2_wd4, xcLE2_wd5, xcLE2_wd6, xcLE2_wd7, xcLE2_wd8, xcLE2_wd9, xcLE2_wd10, xcLE2_wd11, xcLE2_wd12, xcLE2_wd13, xcLE2_wd14, xcLE2_wd15, xcLE2_wd16, xcLE2_wd17, xcLE2_wd18, xcLE2_wd19, xcLE2_wd20, xcLE2_wd21, xcLE2_wd22, xcLE2_wd23, xcLE2_wd24, xcLE2_wd25, xcLE2_wd26, xcLE2_wd27, xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]

end TwoDualizableData

end Cattrace
