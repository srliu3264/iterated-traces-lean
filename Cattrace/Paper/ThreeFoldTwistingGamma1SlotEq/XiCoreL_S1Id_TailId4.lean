import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdCS4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdDefsB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrP
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrQ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrT
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdG3b
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRestationTools

/-! # `XiCoreL_S1Id_TailId4`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). Piece 4 of the identification (my piece 4 of `xcLS1_tail_chainS`, the factors 13 … 14 of `xcLS1_chainLHS`).
The whiskering distributes over the factors (`rebrConj_wlIso`, `rebrConj_wrIso`, `rebrConj_wl_ctx`, `rebrConj_ctx_wr`), the contexts
are aligned to `xcLS1_chainLHS`'s by `rebrConj_ctx'` (XiCoreL_S1Id_TailIdBrP/BrQ), the braid-free letters of the special interchanges by
`XiCoreL_S1Id_TailIdTools`, the boundary bookkeeping is absorbed (`rebr_trans_rebrConj_assoc`, `rebrConj_trans_rebr`) and the stations
are moved by `rebrConj_restation` (XiRestationTools). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option maxHeartbeats 20000000 in
/-- **Piece 4**: `xcLS1_tailId_cS_4` (`xcLS1_tail_chainS_4` written out) whiskered by the prefix and the tail is the corresponding run of
`xcLS1_chainLHS`'s factors,
between the stations `xcLS1_L12`/`xcLS1_L14` and the refined stations. -/
theorem xcLS1_tailId_piece_4 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    wlIso P (wrIso (xcLS1_tailId_cS_4 d) Q) =
      rebr (P.comp ((xcLS1_tailId_HWx_12 d).comp Q)) (xcLS1_L12 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_tailId_brS_12 d P Q hP hQ) ≪≫ (xcLS1_tailId_g_13 d ≪≫ (xcLS1_tailId_g_14 d ≪≫ rebr (xcLS1_WPi (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (P.comp ((xcLS1_tailId_HWx_14 d).comp Q)) (xcLS1_tailId_brS_14 d P Q hP hQ).symm)) := by
  delta xcLS1_tailId_cS_4
  simp only [wrIso_trans, rebrConj_wrIso]
  rw [rebrConj_ctx_wr, rebrConj_ctx_wr]
  simp only [wlIso_trans, rebrConj_wlIso]
  rw [rebrConj_wl_ctx, rebrConj_wl_ctx]
  rw [rebrConj_ctx' (trW (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))).symm ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (xcLS1_tailId_P_13 d) (xcLS1_tailId_Q_13 d) (xcLS1_tailId_brP_13 d P hP) (xcLS1_tailId_brQ_13 d Q hQ)]
  rw [rebrConj_ctx' (icW' ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)))) (((((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (xcLS1_tailId_P_14 d) ((Word.whiskerR (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (xcLS1_tailId_Q_14 d)) (xcLS1_tailId_brP_14 d P hP) (xcLS1_tailId_brQ_14 d Q hQ)]
  delta xcLS1_tailId_g_13 xcLS1_tailId_g_14
  rw [xcLS1_tailId_icW'_free_right (xcLS1_tailId_P_14 d) ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)))) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) (((((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerR (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (xcLS1_tailId_Q_14 d) (by simp only [Word.braids, Word.braidsAux]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (xcLS1_tailId_brT1_14 d) (xcLS1_tailId_brT2_14 d)]
  rw [rebr_trans_rebrConj_assoc, rebrConj_trans_rebr]
  rw [rebrConj_restation₂ _ _ (xcLS1_tailId_brS_13 d P Q hP hQ).symm]

end TwoDualizableData

end Cattrace
