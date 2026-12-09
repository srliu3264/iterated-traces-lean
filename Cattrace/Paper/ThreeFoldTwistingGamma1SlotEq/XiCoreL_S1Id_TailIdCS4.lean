import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailParts4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdWordsS2

/-! # `XiCoreL_S1Id_TailIdCS4`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). Piece 4 of `xcLS1_tail_chainS` with the refined words written out (`Word.subst`/`Word.fill` evaluated), so that the
identification's rewriting works at reducible transparency: `xcLS1_tailId_cS_4` and the equation `xcLS1_tailId_cS_eq_4`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

set_option maxHeartbeats 20000000 in
/-- `xcLS1_tail_chainS_4` with the refined words written out. -/
def xcLS1_tailId_cS_4 (d : TwoDualizableData A) : (xcLS1_tailId_HWx_12 d).eval ≅ (xcLS1_tailId_HWx_14 d).eval :=
  (rebrConj (xcLS1_tailId_HWx_12 d) (xcLS1_tailId_HWx_13 d) (ctxIso (xcLS1_tailId_pre_13 d) (trW (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))).symm ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (xcLS1_tailId_post_13 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) ≪≫
  (rebrConj (xcLS1_tailId_HWx_13 d) (xcLS1_tailId_HWx_14 d) (ctxIso (xcLS1_tailId_pre_14 d) (icW' ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)))) (((((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (xcLS1_tailId_post_14 d)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))

set_option maxHeartbeats 20000000 in
/-- `xcLS1_tail_chainS_4` is its written-out form (the words evaluate to it). -/
theorem xcLS1_tailId_cS_eq_4 (d : TwoDualizableData A) : xcLS1_tail_chainS_4 d = xcLS1_tailId_cS_4 d := by
  delta xcLS1_tail_chainS_4 xcLS1_tailId_cS_4
  dsimp only [xcLS1_tail_S, xcLS1_tail_σ, Word.subst, Word.fill, Obj.subst, Obj.fill]
  rfl

end

end TwoDualizableData

end Cattrace
