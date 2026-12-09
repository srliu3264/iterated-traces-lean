import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiShuffles

/-! # `XiCoreL_E2` stage `xcLE2_i11` (slot side): sh22 L5 L6 -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
set_option linter.unusedSimpArgs false in
theorem xcLE2_i11 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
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
      rebrConj (xcLE2_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd56 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexSVar₁W X₃ X₄ X₉) X₁₀))))))) (xcLE2_wd57 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd64, xcLE2_wd2,
      xcLE2_wd57, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd56 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)) (xcLE2_wd48 X₁
      X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd56, xcLE2_wd8, xcLE2_wd48, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd66 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd67 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexRVar₁W X₃ X₉ X₁₀).symm X₄))))))) (xcLE2_wd68 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd47,
      xcLE2_wd67, xcLE2_wd68, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd66 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₉ X₁₀).symm))))))) (xcLE2_wd70 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd66,
      xcLE2_wd11, xcLE2_wd70, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexSVar₁W X₃ X₄ (X₉.tensor X₁₀)).symm)))))) (xcLE2_wd24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd69,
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
      rebrConj (xcLE2_wd64 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd56 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexSVar₁W X₃ X₄ X₉) X₁₀))))))) (xcLE2_wd57 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd64, xcLE2_wd2,
      xcLE2_wd57, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd56 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)) (xcLE2_wd48 X₁
      X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd56, xcLE2_wd8, xcLE2_wd48, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd72 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (icW' (Word.braid X₃ X₉) (Word.braid X₄ X₁₀)))))))) (xcLE2_wd73 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only
      [xcLE2_wd47, xcLE2_wd72, xcLE2_wd73, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd74 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd75 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (tlW X₉ (hexSVar₁W X₃ X₄ X₁₀).symm))))))) (xcLE2_wd76 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd71,
      xcLE2_wd75, xcLE2_wd76, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd74 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd78 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexSVar₁W X₃ X₄ X₉).symm X₁₀))))))) (xcLE2_wd79 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd74,
      xcLE2_wd78, xcLE2_wd79, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd81 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexRVar₁W (X₃.tensor X₄) X₉ X₁₀).symm)))))) (xcLE2_wd82 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd77,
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
  simp only [xcLE2_wd0, xcLE2_wd2, xcLE2_wd8, xcLE2_wd11, xcLE2_wd22, xcLE2_wd23, xcLE2_wd24, xcLE2_wd25, xcLE2_wd26, xcLE2_wd27, xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, xcLE2_wd33, xcLE2_wd38, xcLE2_wd39, xcLE2_wd47, xcLE2_wd48, xcLE2_wd51, xcLE2_wd52, xcLE2_wd53, xcLE2_wd56, xcLE2_wd57, xcLE2_wd59, xcLE2_wd64, xcLE2_wd65, xcLE2_wd66, xcLE2_wd67, xcLE2_wd68, xcLE2_wd69, xcLE2_wd70, xcLE2_wd71, xcLE2_wd72, xcLE2_wd73, xcLE2_wd74, xcLE2_wd75, xcLE2_wd76, xcLE2_wd77, xcLE2_wd78, xcLE2_wd79, xcLE2_wd80, xcLE2_wd81, xcLE2_wd82, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  -- step: sh22 L5 L6
  have hB := shuffle22_pair X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))) (A := (p22sL1 X₃ X₄
      X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) (M := (p22tL1 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) (N := (p22tL2 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))
      (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) (C := (p22tL3 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))) (M' := (p22tR1 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) (N'
      := (p22tR2 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) (K' := (p22tR3 X₃ X₄ X₉ X₁₀
      (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄)))))) rfl rfl (by simp only [Word.braids, Word.braidsAux,
      Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
      List.append_nil]) rfl rfl rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl (by simp
      only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
  have hT := congrArg (fun e => ctxIso ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor
      (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor
      X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid
      X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇)
      X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆
      (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))) (tlW X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ e)))))) ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅
      (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))
      (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp
      ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor
      X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁)
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))) hB
  simp only [tlW_trans, trW_trans, ctxIso_trans, rebrConj_tlW, rebrConj_trW, rebrConj_tlW_ctx, rebrConj_trW_ctx, tlW_ctx_eq, trW_ctx_eq, rebrConj_conj, ctxIso_rebrConj, rebrConj_ctx_nest] at hT
  have hS := congrArg (fun e => e.symm.hom) hT
  simp only [Iso.trans_symm, Iso.symm_symm_eq, rebrConj_symm, ctxIso_symm, tlW_symm, trW_symm, icW_symm, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.comp_id, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans] at hS
  try clear hB hT
  rw [ctxIso_hom_align_assoc (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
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
      (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (wR₁Tgt X₄ X₉ X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₉.tensor X₁₀) X₄))))))))) (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
      (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
      (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))
      (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor
      X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor
      X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp
      ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂)))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp (s22L3
      X₃ X₄ X₉ X₁₀))))))))) (tlW X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexRVar₁W X₃ X₉ X₁₀).symm X₄))))))) ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc (X₉.tensor X₁₀) X₃ X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ (X₈.tensor (X₂.tensor X₉)) ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor
      X₉))) ((X₁₀.tensor X₃).tensor X₄)))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) ((X₁₀.tensor X₃).tensor
      X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) ((X₁₀.tensor X₃).tensor X₄)).comp ((Word.whiskerL (X₁.tensor
      (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))))) (Word.assoc X₁₀ X₃ X₄)).comp (((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))).whiskerR (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
      (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor
      X₄)))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL (X₁.tensor
      (X₅.tensor (X₆.tensor X₇))) (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄))))).comp (((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR
      (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp (((Word.assoc X₅ (X₆.tensor X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp (((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
      X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀)
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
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
      X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((s22L3post X₃ X₄ X₉ X₁₀).comp (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅
      (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))
      (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp
      ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor
      X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁)
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  rw [ctxIso_hom_align_assoc ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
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
      (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))) (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
      (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
      (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))
      (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor
      X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor
      X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp
      ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂)))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))))))) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₉ X₁₀).symm))))))) ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ (X₉.tensor X₁₀) X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.braid X₃ (X₉.tensor X₁₀)).whiskerR X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc (X₉.tensor X₁₀) X₃ X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₉ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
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
      (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((s22L2 X₃ X₄ X₉ X₁₀).comp (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₁₀.tensor (X₃.tensor
      X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor
      X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.assoc
      X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁
      (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor
      (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor
      X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁)))
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by
      simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil])]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  rw [ctxIso_hom_align_assoc (((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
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
      (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₉.tensor X₁₀))))))))) (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
      (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
      (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))
      (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor
      X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor
      X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp
      ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂)))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv
      X₃ X₄ (X₉.tensor X₁₀)))))))))) (tlW X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (hexSVar₁W X₃ X₄ (X₉.tensor X₁₀)).symm)))))) (((((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₁₀ (X₃.tensor X₄)))))))).comp (((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ ((Word.braid X₂ X₉).whiskerR (X₁₀.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))))).comp (((((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆
      X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.braid X₁ (X₅.tensor (X₆.tensor X₇))).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((((((Word.assoc X₅ (X₆.tensor
      X₇) X₁).whiskerR (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)).whiskerR (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp (Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ ((Word.braid X₂ X₁₀).whiskerR (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))))).comp (((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv
      X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ ((Word.braid X₁ X₈).whiskerR (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))))) ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assoc X₉ X₁₀ (X₃.tensor
      X₄)).comp (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈
      (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))))
      (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈
      (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp only
      [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands,
      List.append_assoc, List.nil_append, List.append_nil])]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  have hS2 := congrArg (fun z => (rebr ((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv
      X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor
      (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor
      X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor
      X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv
      X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid
      X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇)
      X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL
      X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆
      (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp (s22L3 X₃ X₄ X₉ X₁₀))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerR (wR₁Tgt X₃ X₉ X₁₀) X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((s22L3post X₃ X₄ X₉ X₁₀).comp (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅
      (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))
      (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp
      ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor
      X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁)
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL
      X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄
      (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor
      (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))
      (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv
      X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor
      (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor
      X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor
      X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp
      ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor
      (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor
      (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor
      X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor
      X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂)))
      (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (p22tL3 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈
      (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))))
      (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈
      (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp only
      [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])).hom ≫ z ≫ (rebr (((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃
      (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv
      X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor X₈)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp
      ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor
      X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₈)) (X₃.tensor X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor
      X₄))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄))))))
      (X₉.tensor X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁
      (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor X₁₀))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor
      (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄))
      (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor
      X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₃ X₄ (X₉.tensor
      X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₂)) (X₈.tensor (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor
      X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (p22sL1 X₃ X₄ X₉ X₁₀ (Word.id (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))) (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈
      (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))))
      (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor
      X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇
      X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈
      (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor
      (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))))))))))))))))))))))))))))))))))))))))))))))))))) ((((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv
      X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor
      (X₇.tensor X₈))))) (X₉.tensor X₁₀))).comp ((Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₃ X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor X₈)))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL
      X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor X₈)) (X₃.tensor X₄)))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅
      (Word.assoc X₆ (X₇.tensor X₈) (X₃.tensor X₄))))) (X₉.tensor X₁₀)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ X₈ (X₃.tensor X₄)))))) (X₉.tensor X₁₀)).comp ((Word.assoc X₁ (X₂.tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))))
      (X₉.tensor X₁₀)).comp ((Word.whiskerL X₁ (Word.assoc X₂ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄))))) (X₉.tensor X₁₀))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₂ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₃.tensor X₄)))) (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₃.tensor X₄))) (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.assoc X₇ (X₈.tensor (X₃.tensor X₄)) (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ (X₃.tensor X₄) (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assoc X₃ X₄ (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp
      ((Word.whiskerL X₁ (Word.assocInv X₂ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.assocInv X₁ (X₂.tensor (X₅.tensor
      (X₆.tensor X₇))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.braid X₂ (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor
      (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor X₇) X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀))))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assoc
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor X₂))) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor
      X₂)) (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₂) (X₈.tensor (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₂ (X₈.tensor (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₂ X₈ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₂.tensor X₈) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assocInv X₆ (X₇.tensor (X₂.tensor X₈)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₂.tensor X₈))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₂.tensor X₈)))) (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₂ X₈))))) (X₃.tensor (X₄.tensor
      (X₉.tensor X₁₀)))).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor X₂)))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp ((Word.whiskerL X₁
      (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₂))) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₈.tensor X₂)) (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₂) (X₃.tensor
      (X₄.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₂ (X₃.tensor (X₄.tensor (X₉.tensor
      X₁₀)))))))))))))))))))))))))))))))))))))))))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ ((Word.id (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv X₃ X₄ (X₉.tensor X₁₀)))))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid (X₃.tensor X₄) (X₉.tensor X₁₀)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ ((Word.assoc X₉ X₁₀ (X₃.tensor X₄)).comp (Word.id (X₉.tensor (X₁₀.tensor (X₃.tensor X₄))))))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv
      X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (X₁₀.tensor (X₃.tensor X₄))).comp
      ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor
      (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor
      X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor
      X₇) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor
      (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp
      ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅
      (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor
      (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂ X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆
      (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor
      (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))
      (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR
      (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp
      ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor
      (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor
      X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈ (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp
      ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor
      X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor
      X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc
      X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁)
      (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor
      (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil])).hom) hS
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans, rebr_hom_self, Category.id_comp, Category.comp_id] at hS2
  erw [reassoc_of% hS2]
  try clear hS hS2
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

end TwoDualizableData

end Cattrace
