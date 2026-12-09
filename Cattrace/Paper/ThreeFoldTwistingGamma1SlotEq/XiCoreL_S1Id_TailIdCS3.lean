import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdWordsS2

/-! # `XiCoreL_S1Id_TailIdCS3`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). Piece 3 of `xcLS1_tail_chainS` with the refined words written out (`Word.subst`/`Word.fill` evaluated), so that the
identification's rewriting works at reducible transparency: `xcLS1_tailId_cS_3` and the equation `xcLS1_tailId_cS_eq_3`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xcLS1_tail_chainS_3` with the refined words written out. -/
def xcLS1_tailId_cS_3 (d : TwoDualizableData A) : (xcLS1_tailId_HWx_8 d).eval ≅ (xcLS1_tailId_HWx_12 d).eval :=
  (rebrConj (xcLS1_tailId_HWx_8 d) (xcLS1_tailId_HWx_9 d) (ctxIso (xcLS1_tailId_pre_9 d) (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (trW (nuW ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (xcLS1_tailId_post_9 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_9 d) (xcLS1_tailId_HWx_10 d) (ctxIso (xcLS1_tailId_pre_10 d) (icW' (Word.braid (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))) (xcLS1_tailId_post_10 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_10 d) (xcLS1_tailId_HWx_11 d) (ctxIso (xcLS1_tailId_pre_11 d) (icW' (Word.braid (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))) (((((((((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((((Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (xcLS1_tailId_post_11 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_11 d) (xcLS1_tailId_HWx_12 d) (ctxIso (xcLS1_tailId_pre_12 d) (icW' (Word.braid (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))) (((((Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerR (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (xcLS1_tailId_post_12 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))

set_option maxHeartbeats 20000000 in
/-- `xcLS1_tail_chainS_3` is its written-out form (the words evaluate to it). -/
theorem xcLS1_tailId_cS_eq_3 (d : TwoDualizableData A) : xcLS1_tail_chainS_3 d = xcLS1_tailId_cS_3 d := by
  delta xcLS1_tail_chainS_3 xcLS1_tailId_cS_3
  dsimp only [xcLS1_tail_S, xcLS1_tail_σ, Word.subst, Word.fill, Obj.subst, Obj.fill]
  rfl

end

end TwoDualizableData

end Cattrace
