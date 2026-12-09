import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1ChainWords
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdWords
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdWordsS2

/-! # `XiCoreL_S1Id_TailIdDefs`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). The braids of the prefix and of the tail, and the braids equalities of the fifteen stations: `xcLS1_L_i` of
`xcLS1_chainLHS` at the ten atoms is `P ⊙ xcLS1_tail_S d (xcLS1_HW_i d) ⊙ Q` up to bookkeeping. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- The braids of the prefix `G2a^Z G2b^Z G1` of `xcLS1_WZ` before the carried segment. -/
abbrev xcLS1_tailId_prefixB (d : TwoDualizableData A) : List (List B × List B × List B) := [([A, d.dual], [A], [d.dual, A, d.dual, A]), ([A, d.dual], [d.dual], [A, d.dual, A]), ([A, d.dual, A, d.dual, A, d.dual, A], [d.dual], [d.dual])]

/-- The braids of the tail `s8` of `xcLS1_WZ` after the carried segment. -/
abbrev xcLS1_tailId_suffixB (d : TwoDualizableData A) : List (List B × List B × List B) := [([A, d.dual, A], [A, d.dual], [d.dual])]

/-- The source of the refined carried segment (the ten strands, the pair bracketed; the source of `xcLS1_tail_S d (xcLS1_HWZ d)` up to
`rfl`), where the prefix `P` ends. -/
abbrev xcLS1_tailId_src (d : TwoDualizableData A) : Obj B := ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))

/-- The target of the refined carried segment (the target of `xcLS1_tail_S d (xcLS1_HWPi d)` up to `rfl`), where the tail `Q` starts. -/
abbrev xcLS1_tailId_tgt (d : TwoDualizableData A) : Obj B := (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))))

/-- The source of `xcLS1_WZ` at the ten atoms (the ten strands, right-nested), where the prefix `P` starts. -/
abbrev xcLS1_tailId_src₀ (d : TwoDualizableData A) : Obj B := ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))

/-- The target of `xcLS1_WZ` (and of every station) at the ten atoms, where the tail `Q` ends. -/
abbrev xcLS1_tailId_tgt₀ (d : TwoDualizableData A) : Obj B := ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))))

theorem xcLS1_tailId_brS_0 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_0 d).comp Q)).braids = (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_1 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_1 d).comp Q)).braids = (xcLS1_L1 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_2 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_2 d).comp Q)).braids = (xcLS1_L2 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_3 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_3 d).comp Q)).braids = (xcLS1_L3 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_4 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_4 d).comp Q)).braids = (xcLS1_L4 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_5 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_5 d).comp Q)).braids = (xcLS1_L5 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_6 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_6 d).comp Q)).braids = (xcLS1_L6 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

theorem xcLS1_tailId_brS_7 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    (P.comp ((xcLS1_tailId_HWx_7 d).comp Q)).braids = (xcLS1_L7 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil, List.cons_append]
  rewrite (config := { transparency := .default }) [hP, hQ]
  rfl

end TwoDualizableData

end Cattrace
