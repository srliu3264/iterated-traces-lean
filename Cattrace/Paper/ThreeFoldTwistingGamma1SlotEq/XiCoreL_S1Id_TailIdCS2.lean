import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdWordsS2

/-! # `XiCoreL_S1Id_TailIdCS2`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). Piece 2 of `xcLS1_tail_chainS` with the refined words written out (`Word.subst`/`Word.fill` evaluated), so that the
identification's rewriting works at reducible transparency: `xcLS1_tailId_cS_2` and the equation `xcLS1_tailId_cS_eq_2`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xcLS1_tail_chainS_2` with the refined words written out. -/
def xcLS1_tailId_cS_2 (d : TwoDualizableData A) : (xcLS1_tailId_HWx_4 d).eval ≅ (xcLS1_tailId_HWx_8 d).eval :=
  (rebrConj (xcLS1_tailId_HWx_4 d) (xcLS1_tailId_HWx_5 d) (ctxIso (xcLS1_tailId_pre_5 d) (tlW (Obj.atom A) (trW (nuW ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))) (xcLS1_tailId_post_5 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_5 d) (xcLS1_tailId_HWx_6 d) (ctxIso (xcLS1_tailId_pre_6 d) (tlW (Obj.atom A) (trW (hexRVar₁W ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (xcLS1_tailId_post_6 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_6 d) (xcLS1_tailId_HWx_7 d) (ctxIso (xcLS1_tailId_pre_7 d) (tlW (Obj.atom A) (trW (hexSVar₁W (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (xcLS1_tailId_post_7 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_7 d) (xcLS1_tailId_HWx_8 d) (ctxIso (xcLS1_tailId_pre_8 d) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (trW (hexSVar₁W ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (xcLS1_tailId_post_8 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))

set_option maxHeartbeats 20000000 in
/-- `xcLS1_tail_chainS_2` is its written-out form (the words evaluate to it). -/
theorem xcLS1_tailId_cS_eq_2 (d : TwoDualizableData A) : xcLS1_tail_chainS_2 d = xcLS1_tailId_cS_2 d := by
  delta xcLS1_tail_chainS_2 xcLS1_tailId_cS_2
  dsimp only [xcLS1_tail_S, xcLS1_tail_σ, Word.subst, Word.fill, Obj.subst, Obj.fill]
  rfl

end

end TwoDualizableData

end Cattrace
