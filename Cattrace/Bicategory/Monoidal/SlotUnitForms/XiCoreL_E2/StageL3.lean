import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Stations2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_E2.Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiShuffles

/-! # `XiCoreL_E2` stage `xcLE2_i3` (slot side): ex L4 L5, ex L3 L4 -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option maxHeartbeats 40000000 in
set_option linter.unusedSimpArgs false in
theorem xcLE2_i3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' ((Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).symm (xcLE2_wd33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd39,
      xcLE2_wd33, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexSVar₁W X₃ X₄ X₉) X₁₀))))))) (xcLE2_wd41 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd38, xcLE2_wd2,
      xcLE2_wd41, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd42 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀))).symm
      (xcLE2_wd43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd40, xcLE2_wd5, xcLE2_wd43, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd42 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd34 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).symm
      (xcLE2_wd35 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd42, xcLE2_wd8, xcLE2_wd35, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd34 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd36 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₉ X₁₀).symm))))))) (xcLE2_wd37 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd34,
      xcLE2_wd11, xcLE2_wd37, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd36 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.assocInv X₃ X₁₀ X₄).comp ((Word.braid
      X₃ X₁₀).whiskerR X₄)).comp (Word.assoc X₁₀ X₃ X₄))).symm (xcLE2_wd18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd36, xcLE2_wd17, xcLE2_wd18, Word.braids,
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
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) =
    rebrConj (xcLE2_wd0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' ((Word.braid
      X₁ (X₅.tensor (X₆.tensor X₇))).comp ((Word.assoc X₅ (X₆.tensor X₇) X₁).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)))) (((Word.whiskerL X₈ (Word.whiskerL
      X₉ (Word.whiskerL X₂ (Word.assocInv X₃ X₁₀ X₄)))).comp (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ ((Word.braid X₃ X₁₀).whiskerR X₄))))).comp (Word.whiskerL
      X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄)))))).symm (xcLE2_wd33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd0, xcLE2_wd39,
      xcLE2_wd33, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW X₁
      (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexSVar₁W X₃ X₄ X₉) X₁₀))))))) (xcLE2_wd41 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd38, xcLE2_wd2,
      xcLE2_wd41, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd42 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (Word.whiskerL X₃ (Word.braid X₄ X₁₀))).symm
      (xcLE2_wd43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd40, xcLE2_wd5, xcLE2_wd43, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd42 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd44 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd45 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.assocInv X₃ X₁₀ X₄).comp ((Word.braid
      X₃ X₁₀).whiskerR X₄)).comp (Word.assoc X₁₀ X₃ X₄))).symm (xcLE2_wd46 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd42, xcLE2_wd45, xcLE2_wd46, Word.braids,
      Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd44 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW'
      (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).symm
      (xcLE2_wd48 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd44, xcLE2_wd8, xcLE2_wd48, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
      List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd49 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₉ X₁₀).symm))))))) (xcLE2_wd50 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd47,
      xcLE2_wd11, xcLE2_wd50, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) rfl ≪≫
      rebrConj (xcLE2_wd49 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLE2_wd19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xcLE2_wd20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tlW
      X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW X₈ (tlW X₂ (trW (hexRVar₁W X₃ X₉ X₁₀).symm X₄))))))) (xcLE2_wd21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [xcLE2_wd49,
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
  simp only [xcLE2_wd0, xcLE2_wd2, xcLE2_wd5, xcLE2_wd8, xcLE2_wd11, xcLE2_wd16, xcLE2_wd17, xcLE2_wd18, xcLE2_wd19, xcLE2_wd20, xcLE2_wd21, xcLE2_wd22, xcLE2_wd23, xcLE2_wd24, xcLE2_wd25, xcLE2_wd26, xcLE2_wd27, xcLE2_wd28, xcLE2_wd29, xcLE2_wd30, xcLE2_wd33, xcLE2_wd34, xcLE2_wd35, xcLE2_wd36, xcLE2_wd37, xcLE2_wd38, xcLE2_wd39, xcLE2_wd40, xcLE2_wd41, xcLE2_wd42, xcLE2_wd43, xcLE2_wd44, xcLE2_wd45, xcLE2_wd46, xcLE2_wd47, xcLE2_wd48, xcLE2_wd49, xcLE2_wd50, Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.id_comp, Category.assoc, rebr_hom_trans_assoc]
  -- step: ex L4 L5
  rw [exchange_free ((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈ (X₉.tensor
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
      X₂ (X₃.tensor (X₄.tensor (X₉.tensor X₁₀)))))))))) ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₁₀ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assocInv X₃ X₉ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ (X₃.tensor X₉) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor
      X₉)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₁₀.tensor
      X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL
      X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉))))) (X₁₀.tensor X₄))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerR (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (X₁₀.tensor X₄)).comp ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))))
      (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL
      X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL
      X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv
      X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor
      (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv
      X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor
      X₉))))) (X₃.tensor (X₁₀.tensor X₄)))))))))))))))))))))))) ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor
      X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc
      X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈
      (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc
      X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor
      X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄)))))).comp ((Word.assocInv
      X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL (X₁.tensor (X₅.tensor (X₆.tensor X₇)))
      (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄))))).comp ((Word.whiskerR (Word.braid X₁ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.assoc X₆ X₇ X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.assoc
      X₅ (X₆.tensor (X₇.tensor X₁)) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor X₁) (X₈.tensor
      (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ X₁ (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.assocInv X₂
      X₁₀ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assocInv X₉ (X₂.tensor X₁₀)
      (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assocInv X₈ (X₉.tensor (X₂.tensor X₁₀)) (X₃.tensor
      X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))) (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor
      (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor X₁₀))))) (X₃.tensor X₄))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₂.tensor
      X₁₀)))))) (X₃.tensor X₄)).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.braid X₂ X₁₀))))))) (X₃.tensor X₄)).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))))) (X₃.tensor X₄)).comp
      ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))))) (X₃.tensor X₄))).comp ((Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assoc X₇ (X₁.tensor (X₈.tensor (X₉.tensor (X₁₀.tensor X₂)))) (X₃.tensor X₄)))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc
      X₁ (X₈.tensor (X₉.tensor (X₁₀.tensor X₂))) (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.assoc X₈
      (X₉.tensor (X₁₀.tensor X₂)) (X₃.tensor X₄)))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.assoc
      X₉ (X₁₀.tensor X₂) (X₃.tensor X₄))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₁ (Word.whiskerL X₈ (Word.whiskerL X₉
      (Word.assoc X₁₀ X₂ (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₁ X₈ (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₁.tensor X₈) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp
      ((Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₁.tensor X₈)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.assocInv X₅ (X₆.tensor (X₇.tensor
      (X₁.tensor X₈))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.whiskerR (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid
      X₁ X₈)))) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))).comp ((Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor X₁))) (X₉.tensor (X₁₀.tensor (X₂.tensor
      (X₃.tensor X₄))))).comp ((Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor X₁)) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor X₁) (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄))))))).comp (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))) (tlW X₁ (tlW X₅ (tlW X₆ (tlW X₇ (tlW
      X₈ (tlW X₂ (tlW X₃ (hexRVar₁W X₄ X₉ X₁₀).symm))))))) (icW' (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid
      X₂ X₉)))))) (((Word.assocInv X₃ X₁₀ X₄).comp ((Word.braid X₃ X₁₀).whiskerR X₄)).comp (Word.assoc X₁₀ X₃ X₄))).symm]
  all_goals try simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]
  -- step: ex L3 L4
  rw [exchange_free ((((((((((((Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ X₈
      (X₉.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor X₈) (X₉.tensor
      X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.whiskerL X₄ (Word.assocInv X₅ (X₆.tensor (X₇.tensor X₈)) (X₉.tensor X₁₀))))))).comp
      (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assocInv X₄ (X₅.tensor (X₆.tensor (X₇.tensor X₈))) (X₉.tensor X₁₀)))))).comp (Word.whiskerL X₁
      (Word.whiskerL X₂ (Word.assocInv X₃ (X₄.tensor (X₅.tensor (X₆.tensor (X₇.tensor X₈)))) (X₉.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.whiskerL X₂ ((Word.assocInv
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
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ ((Word.braid X₄ X₉).whiskerR X₁₀))))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.whiskerL X₃ (Word.assoc X₉ X₄ X₁₀)))))))))).comp (((((((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assocInv X₃ X₉ (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assocInv X₂ (X₃.tensor X₉) (X₄.tensor X₁₀)))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ (X₂.tensor (X₃.tensor X₉)) (X₄.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.assocInv X₇ (X₈.tensor (X₂.tensor (X₃.tensor X₉))) (X₄.tensor X₁₀)))))).comp (Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor
      (X₂.tensor (X₃.tensor X₉)))) (X₄.tensor X₁₀))))).comp (Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉))))) (X₄.tensor
      X₁₀)))).comp (Word.assocInv X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₃.tensor X₉)))))) (X₄.tensor X₁₀)))) ((Word.assoc X₁ (X₅.tensor (X₆.tensor
      (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))))) (X₁₀.tensor X₄)).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor
      X₃))))) (X₁₀.tensor X₄))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₂.tensor (X₉.tensor X₃)))) (X₁₀.tensor X₄)))).comp
      ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₂.tensor (X₉.tensor X₃))) (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.whiskerL
      X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₂.tensor (X₉.tensor X₃)) (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₂ (X₉.tensor X₃) (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.assoc X₉ X₃ (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.assocInv X₂ X₉ (X₃.tensor (X₁₀.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇
      (Word.assocInv X₈ (X₂.tensor X₉) (X₃.tensor (X₁₀.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assocInv X₇ (X₈.tensor
      (X₂.tensor X₉)) (X₃.tensor (X₁₀.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ (X₇.tensor (X₈.tensor (X₂.tensor X₉))) (X₃.tensor
      (X₁₀.tensor X₄))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉)))) (X₃.tensor (X₁₀.tensor X₄)))).comp (Word.assocInv
      X₁ (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₂.tensor X₉))))) (X₃.tensor (X₁₀.tensor X₄))))))))))))))) ((Word.assoc X₁ (X₅.tensor (X₆.tensor (X₇.tensor
      (X₈.tensor (X₉.tensor X₂))))) (X₁₀.tensor (X₃.tensor X₄))).comp ((Word.whiskerL X₁ (Word.assoc X₅ (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₂)))) (X₁₀.tensor
      (X₃.tensor X₄)))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assoc X₆ (X₇.tensor (X₈.tensor (X₉.tensor X₂))) (X₁₀.tensor (X₃.tensor X₄))))).comp ((Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.assoc X₇ (X₈.tensor (X₉.tensor X₂)) (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅
      (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₈ (X₉.tensor X₂) (X₁₀.tensor (X₃.tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL
      X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.assoc X₉ X₂ (X₁₀.tensor (X₃.tensor X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL
      X₇ (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assocInv X₁₀ X₃ X₄)))))))).comp ((Word.whiskerL X₁ (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor
      (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))))).comp ((Word.whiskerL X₁ (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor
      X₃).tensor X₄)))))).comp ((Word.assocInv X₁ (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor (X₂.tensor ((X₁₀.tensor X₃).tensor X₄))))).comp ((Word.whiskerL
      (X₁.tensor (X₅.tensor (X₆.tensor X₇))) (Word.whiskerL X₈ (Word.whiskerL X₉ (Word.whiskerL X₂ (Word.assoc X₁₀ X₃ X₄))))).comp ((Word.whiskerR (Word.braid X₁
      (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor (X₂.tensor (X₁₀.tensor (X₃.tensor X₄)))))).comp ((Word.whiskerR (Word.assoc X₅ (X₆.tensor X₇) X₁) (X₈.tensor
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
      X₆ (Word.whiskerL X₇ (Word.assoc X₈ X₁ (X₉.tensor (X₁₀.tensor (X₂.tensor (X₃.tensor X₄)))))))))))))))))))))))))))))))))))))))))))))))) (icW' (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.whiskerL X₂ (Word.braid X₃ X₉))))))) (Word.braid X₄ X₁₀)).symm (icW' (Word.whiskerL
      X₁ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerL X₈ (Word.braid X₂ X₉)))))) (((Word.assocInv X₃ X₁₀ X₄).comp ((Word.braid X₃ X₁₀).whiskerR
      X₄)).comp (Word.assoc X₁₀ X₃ X₄))).symm]
  all_goals try simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
  try simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

end TwoDualizableData

end Cattrace
