import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdDefs

/-! # `XiCoreL_S1Id_TailIdBrP`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). The braids equalities of the fourteen left contexts: `P ⊙ xcLS1_tail_S d pre_i` against the left context of
`xcLS1_chainLHS`'s factor `i` (for the factors 4 with the braid-free letter moved out of the interchange block, `XiCoreL_S1Id_TailIdTools`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

theorem xcLS1_tailId_brP_1 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_1 d)).braids = (xcLS1_tailId_P_1 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_2 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_2 d)).braids = (xcLS1_tailId_P_2 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_3 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_3 d)).braids = (xcLS1_tailId_P_3 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_4 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_4 d)).braids = ((xcLS1_tailId_P_4 d).comp (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_5 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_5 d)).braids = (xcLS1_tailId_P_5 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_6 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_6 d)).braids = (xcLS1_tailId_P_6 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_7 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_7 d)).braids = (xcLS1_tailId_P_7 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_8 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_8 d)).braids = (xcLS1_tailId_P_8 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_9 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_9 d)).braids = (xcLS1_tailId_P_9 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_10 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_10 d)).braids = (xcLS1_tailId_P_10 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_11 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_11 d)).braids = (xcLS1_tailId_P_11 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_12 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_12 d)).braids = (xcLS1_tailId_P_12 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_13 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_13 d)).braids = (xcLS1_tailId_P_13 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

theorem xcLS1_tailId_brP_14 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) :
    (P.comp (xcLS1_tailId_pre_14 d)).braids = (xcLS1_tailId_P_14 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP]
  rfl

end TwoDualizableData

end Cattrace
