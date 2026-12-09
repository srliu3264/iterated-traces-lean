import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdCS1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdDefsB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrP
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrQ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrT
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdG3b
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRestationTools

/-! # `XiCoreL_S1Id_TailId1`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). Piece 1 of the identification (my piece 1 of `xcLS1_tail_chainS`, the factors 1 … 4 of `xcLS1_chainLHS`).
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
/-- **Piece 1**: `xcLS1_tailId_cS_1` (`xcLS1_tail_chainS_1` written out) whiskered by the prefix and the tail is the corresponding run of
`xcLS1_chainLHS`'s factors,
between the stations `xcLS1_L0`/`xcLS1_L4` and the refined stations. -/
theorem xcLS1_tailId_piece_1 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    wlIso P (wrIso (xcLS1_tailId_cS_1 d) Q) =
      rebr (P.comp ((xcLS1_tailId_HWx_0 d).comp Q)) (xcLS1_WZ (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_tailId_brS_0 d P Q hP hQ) ≪≫ (xcLS1_tailId_g_1 d ≪≫ (xcLS1_tailId_g_2 d ≪≫ (xcLS1_tailId_g_3 d ≪≫ (xcLS1_tailId_g_4 d ≪≫ rebr (xcLS1_L4 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (P.comp ((xcLS1_tailId_HWx_4 d).comp Q)) (xcLS1_tailId_brS_4 d P Q hP hQ).symm)))) := by
  delta xcLS1_tailId_cS_1
  simp only [wrIso_trans, rebrConj_wrIso]
  rw [rebrConj_ctx_wr, rebrConj_ctx_wr, rebrConj_ctx_wr, rebrConj_ctx_wr]
  simp only [wlIso_trans, rebrConj_wlIso]
  rw [rebrConj_wl_ctx, rebrConj_wl_ctx, rebrConj_wl_ctx, rebrConj_wl_ctx]
  rw [rebrConj_ctx' (trW (hexRVar₁W ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (xcLS1_tailId_P_1 d) (xcLS1_tailId_Q_1 d) (xcLS1_tailId_brP_1 d P hP) (xcLS1_tailId_brQ_1 d Q hQ)]
  rw [rebrConj_ctx' (trW (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (xcLS1_tailId_P_2 d) (xcLS1_tailId_Q_2 d) (xcLS1_tailId_brP_2 d P hP) (xcLS1_tailId_brQ_2 d Q hQ)]
  rw [rebrConj_ctx' (tlW (Obj.atom A) (trW (hexSVar₁W ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))) (xcLS1_tailId_P_3 d) (xcLS1_tailId_Q_3 d) (xcLS1_tailId_brP_3 d P hP) (xcLS1_tailId_brQ_3 d Q hQ)]
  rw [rebrConj_ctx' (icW' (Word.whiskerL (Obj.atom A) (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual))) ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))).symm ((xcLS1_tailId_P_4 d).comp (Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (xcLS1_tailId_Q_4 d) (xcLS1_tailId_brP_4 d P hP) (xcLS1_tailId_brQ_4 d Q hQ)]
  delta xcLS1_tailId_g_1 xcLS1_tailId_g_2 xcLS1_tailId_g_3 xcLS1_tailId_g_4
  rw [xcLS1_tailId_icW'_symm_free_left (xcLS1_tailId_P_4 d) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom A) (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual))) ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))) (xcLS1_tailId_Q_4 d) (by simp only [Word.braids, Word.braidsAux]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) _ _ (xcLS1_tailId_brT1_4 d) (xcLS1_tailId_brT2_4 d)]
  rw [rebr_trans_rebrConj_assoc, rebrConj_trans_rebr]
  rw [rebrConj_restation₄ _ _ _ _ (xcLS1_tailId_brS_1 d P Q hP hQ).symm (xcLS1_tailId_brS_2 d P Q hP hQ).symm (xcLS1_tailId_brS_3 d P Q hP hQ).symm]

end TwoDualizableData

end Cattrace
