import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiShuffles

/-! # `XiCoreL_E2` stage `xcLE2_i22` (slot side): rebrR L3 (X₁.tensor (X₅.tensor (X₆.tensor (X₇. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
set_option linter.unusedSimpArgs false in
theorem xcLE2_i22 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW ((Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))) (xcLE2_wd33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd39, xcLE2_wd33,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd51 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd52 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))
      (xcLE2_wd53 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd38, xcLE2_wd52, xcLE2_wd53, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd51 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd65 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) ((Word.braid X₃ X₁₀).whiskerR X₄)) (xcLE2_wd59
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd51, xcLE2_wd65, xcLE2_wd59, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd107 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd108 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      ((((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂).tensor X₉) (hexSVar₁W X₃ X₄ X₁₀).symm) (xcLE2_wd109 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp
      only [xcLE2_wd64, xcLE2_wd108, xcLE2_wd109, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd107 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd81 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexRVar₁W (X₃.tensor X₄) X₉ X₁₀).symm)))))) (xcLE2_wd82 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd107,
      xcLE2_wd81, xcLE2_wd82, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (((Word.assocInv X₃ X₄ (X₉.tensor X₁₀)).comp (Word.braid (X₃.tensor
      X₄) (X₉.tensor X₁₀))).comp (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))) (xcLE2_wd27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd80, xcLE2_wd26, xcLE2_wd27,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      ((Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂))))) (((Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))).comp (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄))))) (xcLE2_wd30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd25, xcLE2_wd29, xcLE2_wd30, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, Word.braids, Word.braidsAux,
      Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) =
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW ((Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))) (xcLE2_wd33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd39, xcLE2_wd33,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd51 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd52 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀)))
      (xcLE2_wd53 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd38, xcLE2_wd52, xcLE2_wd53, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd51 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd65 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) ((Word.braid X₃ X₁₀).whiskerR X₄)) (xcLE2_wd59
      X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd51, xcLE2_wd65, xcLE2_wd59, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd110 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd111 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (hexSVar₁W X₃ X₄ X₁₀).symm) (xcLE2_wd112 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp
      only [xcLE2_wd64, xcLE2_wd111, xcLE2_wd112, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd110 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd81 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexRVar₁W (X₃.tensor X₄) X₉ X₁₀).symm)))))) (xcLE2_wd82 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd110,
      xcLE2_wd81, xcLE2_wd82, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (((Word.assocInv X₃ X₄ (X₉.tensor X₁₀)).comp (Word.braid (X₃.tensor
      X₄) (X₉.tensor X₁₀))).comp (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))) (xcLE2_wd27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd80, xcLE2_wd26, xcLE2_wd27,
      Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW
      ((Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ X₇ X₂))))) (((Word.whiskerL X₈ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))).comp (Word.whiskerL X₈ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₈ (Word.assoc X₉ X₁₀ (X₃.tensor X₄))))) (xcLE2_wd30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd25, xcLE2_wd29, xcLE2_wd30, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, Word.braids, Word.braidsAux,
      Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  ext
  simp only [xcLE2_wd0, xcLE2_wd25, xcLE2_wd26, xcLE2_wd27, xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, xcLE2_wd33, xcLE2_wd38, xcLE2_wd39, xcLE2_wd51, xcLE2_wd52, xcLE2_wd53, xcLE2_wd59, xcLE2_wd64, xcLE2_wd65, xcLE2_wd80, xcLE2_wd81, xcLE2_wd82, xcLE2_wd107, xcLE2_wd108, xcLE2_wd109, xcLE2_wd110, xcLE2_wd111, xcLE2_wd112, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  -- step: rebrR L3 (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.te
  rw [ctxIso_hom_align_assoc ((((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈)
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv
      X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor
      X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor
      X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))).whiskerR (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ ((Word.assoc X₅
      (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)).whiskerR
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))))).comp (Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
      ((X₃.tensor X₄).tensor X₁₀)))))))).comp (Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))))).comp
      (Word.assocInv ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))).comp (Word.assocInv (((X₁.tensor X₅).tensor
      X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor
      ((X₃.tensor X₄).tensor X₁₀)))).comp (Word.assocInv (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ ((X₃.tensor X₄).tensor X₁₀))) ((((((((((((((((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor
      (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR
      (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
      (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid
      X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid
      X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))))).comp (Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))))).comp
      (Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))))).comp (Word.assocInv ((X₁.tensor X₅).tensor
      X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))).comp (Word.assocInv (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor
      ((X₃.tensor X₄).tensor X₁₀))))).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))).comp (Word.assocInv
      (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ ((X₃.tensor X₄).tensor X₁₀))) (tlW ((((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor
      X₂).tensor X₉) (hexSVar₁W X₃ X₄ X₁₀).symm) ((Word.assoc (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor
      X₇) X₈ (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.assoc (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assoc X₁ X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₈ (X₂.tensor X₉) ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor
      (X₂.tensor X₉)) ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) ((X₁₀.tensor
      X₃).tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) ((X₁₀.tensor X₃).tensor X₄))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) ((X₁₀.tensor X₃).tensor X₄)).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₂.tensor X₉)))))) (Word.assoc X₁₀ X₃ X₄)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid
      X₂ X₉)))))).whiskerR (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor
      X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
      X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor
      X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor X₇)))
      (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄))))).comp (((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      (((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor
      (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp
      (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor
      X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor
      (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor
      X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅
      (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor
      X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ((Word.whiskerR ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor
      X₈) X₂ X₉).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor X₉)).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor
      X₉))).comp ((Word.assoc (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉)))).comp (Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))))))
      (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerR ((Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))).comp ((Word.assocInv (X₁.tensor
      X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉)))).comp ((Word.assocInv ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp ((Word.assocInv (((X₁.tensor
      X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor X₉)).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor
      X₇).tensor X₈) X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor
      X₄))))).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc (X₁.tensor X₅)
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL
      X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ ((X₁₀.tensor
      X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) ((X₁₀.tensor X₃).tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) ((X₁₀.tensor X₃).tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) ((X₁₀.tensor X₃).tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))
      ((X₁₀.tensor X₃).tensor X₄)).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (Word.assoc X₁₀ X₃ X₄)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor X₇))) (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
      X₁₀ X₃ X₄))))).comp (((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.assoc
      X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
      X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by
      simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil])]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  have hW := xcLE2_tlW_rebracket ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ X₉).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇)
      X₈ (X₂.tensor X₉)).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp ((Word.assoc (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))).comp (Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))))))) (hexSVar₁W X₃ X₄ X₁₀).symm ((((((((((((((((((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor
      (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR
      (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp
      ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor
      X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor
      X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp
      (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor
      (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆
      (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₂ X₈).whiskerR (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))))).comp
      (Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))))).comp (Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor
      (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))))).comp (Word.assocInv ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor
      X₄).tensor X₁₀)))))).comp (Word.assocInv (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))).comp (Word.assocInv
      ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))).comp (Word.assocInv (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor
      X₈).tensor X₂) X₉ ((X₃.tensor X₄).tensor X₁₀))) ((Word.whiskerR ((Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))).comp ((Word.assocInv
      (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉)))).comp ((Word.assocInv ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp ((Word.assocInv
      (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor X₉)).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ X₉))))) (X₁₀.tensor (X₃.tensor
      X₄))).comp ((Word.assoc (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc ((((X₁.tensor X₅).tensor
      X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor (X₁₀.tensor
      (X₃.tensor X₄))))).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc (X₁.tensor
      X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL
      X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ ((X₁₀.tensor
      X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) ((X₁₀.tensor X₃).tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) ((X₁₀.tensor X₃).tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) ((X₁₀.tensor X₃).tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))
      ((X₁₀.tensor X₃).tensor X₄)).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (Word.assoc X₁₀ X₃ X₄)).comp
      (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor X₇))) (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc
      X₁₀ X₃ X₄))))).comp (((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.assoc
      X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor
      (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor
      X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by
      simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Obj.strands, List.append_assoc]) (x
      := (((((((((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
      X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄
      (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor
      (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR
      (X₉.tensor X₁₀)))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid
      X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid
      X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))))).comp (Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))))).comp
      (Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))))).comp (Word.assocInv ((X₁.tensor X₅).tensor
      X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))).comp (Word.assocInv (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor
      ((X₃.tensor X₄).tensor X₁₀))))).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))).comp (Word.assocInv
      (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ ((X₃.tensor X₄).tensor X₁₀))).comp ((Word.whiskerL ((((((X₁.tensor X₅).tensor X₆).tensor
      X₇).tensor X₈).tensor X₂).tensor X₉) (wS₁Tgt X₃ X₄ X₁₀)).comp ((Word.whiskerR ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ X₉).comp
      ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor X₉)).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp ((Word.assoc
      (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉)))).comp (Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))))))) (X₁₀.tensor (X₃.tensor
      X₄))).comp ((Word.whiskerR ((Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))).comp ((Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉)))).comp ((Word.assocInv ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp ((Word.assocInv (((X₁.tensor X₅).tensor X₆).tensor X₇)
      X₈ (X₂.tensor X₉)).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc (((((X₁.tensor
      X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor
      (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.assoc
      ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor
      (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) ((X₁₀.tensor X₃).tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) ((X₁₀.tensor X₃).tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) ((X₁₀.tensor X₃).tensor X₄)).comp
      ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (Word.assoc X₁₀ X₃ X₄)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))
      (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor
      X₃).tensor X₄)))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL
      (X₁.tensor (X₅.tensor (X₆.tensor X₇))) (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄))))).comp (((Word.braid X₁ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv
      X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor
      X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂
      X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈
      (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc
      X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (y := (((((((((((((((((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor
      (X₇.tensor X₈)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))).whiskerR
      (X₉.tensor X₁₀))))).comp ((((((((Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)).whiskerR (X₉.tensor X₁₀)))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))).whiskerR (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈
      (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
      (Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ ((Word.braid
      X₂ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (((((Word.whiskerL X₁ ((Word.assoc X₅ (X₆.tensor X₇) X₂).whiskerR
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁ ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂)).whiskerR (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid
      X₂ X₈).whiskerR (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assocInv X₃ (X₄.tensor X₉) X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.assocInv X₃ X₄ X₉).whiskerR X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.braid (X₃.tensor X₄) X₉).whiskerR X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ (X₃.tensor X₄) X₁₀))))))))).comp (Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))))).comp
      (Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀))))))).comp (Word.assocInv ((X₁.tensor X₅).tensor
      X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))))).comp (Word.assocInv (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor
      ((X₃.tensor X₄).tensor X₁₀))))).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor ((X₃.tensor X₄).tensor X₁₀)))).comp (Word.assocInv
      (((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ ((X₃.tensor X₄).tensor X₁₀))).comp ((Word.whiskerL ((((((X₁.tensor X₅).tensor X₆).tensor
      X₇).tensor X₈).tensor X₂).tensor X₉) (Word.braid (X₃.tensor X₄) X₁₀)).comp ((Word.whiskerR ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈)
      X₂ X₉).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor X₉)).comp ((Word.assoc ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp
      ((Word.assoc (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉)))).comp (Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))))))) (X₁₀.tensor
      (X₃.tensor X₄))).comp ((Word.whiskerR ((Word.assocInv X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))).comp ((Word.assocInv (X₁.tensor X₅) X₆ (X₇.tensor
      (X₈.tensor (X₂.tensor X₉)))).comp ((Word.assocInv ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor X₉))).comp ((Word.assocInv (((X₁.tensor X₅).tensor X₆).tensor
      X₇) X₈ (X₂.tensor X₉)).comp (Word.assocInv ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc (((((X₁.tensor
      X₅).tensor X₆).tensor X₇).tensor X₈).tensor X₂) X₉ (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc ((((X₁.tensor X₅).tensor X₆).tensor X₇).tensor X₈) X₂ (X₉.tensor
      (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assoc (((X₁.tensor X₅).tensor X₆).tensor X₇) X₈ (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.assoc
      ((X₁.tensor X₅).tensor X₆) X₇ (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc (X₁.tensor X₅) X₆ (X₇.tensor (X₈.tensor (X₂.tensor
      (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assoc X₁ X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) ((X₁₀.tensor X₃).tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) ((X₁₀.tensor X₃).tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) ((X₁₀.tensor X₃).tensor X₄)).comp
      ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (Word.assoc X₁₀ X₃ X₄)).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))
      (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor
      X₃).tensor X₄)))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL
      (X₁.tensor (X₅.tensor (X₆.tensor X₇))) (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄))))).comp (((Word.braid X₁ (X₅.tensor (X₆.tensor
      X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv
      X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor
      X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀)))))) (X₃.tensor X₄)).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂
      X₁₀))))))).whiskerR (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈
      (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc
      X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))).whiskerR
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp only [Word.braids, Word.braidsAux,
      Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
  have hW' := congrArg Iso.hom hW
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans] at hW'
  erw [← hW']
  try clear hW hW'
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

end TwoDualizableData

end Cattrace
