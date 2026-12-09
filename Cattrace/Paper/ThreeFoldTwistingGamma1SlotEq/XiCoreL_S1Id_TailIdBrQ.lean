import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdDefs

/-! # `XiCoreL_S1Id_TailIdBrQ`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). The braids equalities of the fourteen right contexts: `xcLS1_tail_S d post_i ⊙ Q` against the right context of
`xcLS1_chainLHS`'s factor `i` (for the factors 10, 11, 12, 14 with the braid-free letter moved out of the interchange block). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

theorem xcLS1_tailId_brQ_1 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_1 d).comp Q).braids = (xcLS1_tailId_Q_1 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_2 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_2 d).comp Q).braids = (xcLS1_tailId_Q_2 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_3 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_3 d).comp Q).braids = (xcLS1_tailId_Q_3 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_4 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_4 d).comp Q).braids = (xcLS1_tailId_Q_4 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_5 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_5 d).comp Q).braids = (xcLS1_tailId_Q_5 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_6 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_6 d).comp Q).braids = (xcLS1_tailId_Q_6 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_7 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_7 d).comp Q).braids = (xcLS1_tailId_Q_7 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_8 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_8 d).comp Q).braids = (xcLS1_tailId_Q_8 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_9 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_9 d).comp Q).braids = (xcLS1_tailId_Q_9 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_10 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_10 d).comp Q).braids = ((Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))).comp (xcLS1_tailId_Q_10 d)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_11 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_11 d).comp Q).braids = ((Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp (xcLS1_tailId_Q_11 d)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_12 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_12 d).comp Q).braids = ((Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp (xcLS1_tailId_Q_12 d)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_13 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_13 d).comp Q).braids = (xcLS1_tailId_Q_13 d).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

theorem xcLS1_tailId_brQ_14 (d : TwoDualizableData A) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d)) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    ((xcLS1_tailId_post_14 d).comp Q).braids = ((Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (xcLS1_tailId_Q_14 d)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hQ]
  rfl

end TwoDualizableData

end Cattrace
