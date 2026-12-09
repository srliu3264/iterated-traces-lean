import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdCS2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdDefsB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrP
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrQ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdBrT
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdG3b
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id_TailIdTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRestationTools

/-! # `XiCoreL_S1Id_TailId2`

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`, stated with the prefix `P` and the tail `Q` as parameters with the braids of the three braidings `G2a^Z G2b^Z G1`
and of `s8`). Piece 2 of the identification (my piece 2 of `xcLS1_tail_chainS`, the factors 5 … 8 of `xcLS1_chainLHS`).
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
/-- **Piece 2**: `xcLS1_tailId_cS_2` (`xcLS1_tail_chainS_2` written out) whiskered by the prefix and the tail is the corresponding run of
`xcLS1_chainLHS`'s factors,
between the stations `xcLS1_L4`/`xcLS1_L8` and the refined stations. -/
theorem xcLS1_tailId_piece_2 (d : TwoDualizableData A) (P : Word (xcLS1_tailId_src₀ d) (xcLS1_tailId_src d)) (Q : Word (xcLS1_tailId_tgt d) (xcLS1_tailId_tgt₀ d))
    (hP : P.braidsAux [] = xcLS1_tailId_prefixB d) (hQ : Q.braidsAux [] = xcLS1_tailId_suffixB d) :
    wlIso P (wrIso (xcLS1_tailId_cS_2 d) Q) =
      rebr (P.comp ((xcLS1_tailId_HWx_4 d).comp Q)) (xcLS1_L4 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_tailId_brS_4 d P Q hP hQ) ≪≫ (xcLS1_tailId_g_5 d ≪≫ (xcLS1_tailId_g_6 d ≪≫ (xcLS1_tailId_g_7 d ≪≫ (xcLS1_tailId_g_8 d ≪≫ rebr (xcLS1_L8 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (P.comp ((xcLS1_tailId_HWx_8 d).comp Q)) (xcLS1_tailId_brS_8 d P Q hP hQ).symm)))) := by
  delta xcLS1_tailId_cS_2
  simp only [wrIso_trans, rebrConj_wrIso]
  rw [rebrConj_ctx_wr, rebrConj_ctx_wr, rebrConj_ctx_wr, rebrConj_ctx_wr]
  simp only [wlIso_trans, rebrConj_wlIso]
  rw [rebrConj_wl_ctx, rebrConj_wl_ctx, rebrConj_wl_ctx, rebrConj_wl_ctx]
  rw [rebrConj_ctx' (tlW (Obj.atom A) (trW (nuW ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))) (xcLS1_tailId_P_5 d) (xcLS1_tailId_Q_5 d) (xcLS1_tailId_brP_5 d P hP) (xcLS1_tailId_brQ_5 d Q hQ)]
  rw [rebrConj_ctx' (tlW (Obj.atom A) (trW (hexRVar₁W ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (xcLS1_tailId_P_6 d) (xcLS1_tailId_Q_6 d) (xcLS1_tailId_brP_6 d P hP) (xcLS1_tailId_brQ_6 d Q hQ)]
  rw [rebrConj_ctx' (tlW (Obj.atom A) (trW (hexSVar₁W (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (xcLS1_tailId_P_7 d) (xcLS1_tailId_Q_7 d) (xcLS1_tailId_brP_7 d P hP) (xcLS1_tailId_brQ_7 d Q hQ)]
  rw [rebrConj_ctx' (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (trW (hexSVar₁W ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (xcLS1_tailId_P_8 d) (xcLS1_tailId_Q_8 d) (xcLS1_tailId_brP_8 d P hP) (xcLS1_tailId_brQ_8 d Q hQ)]
  delta xcLS1_tailId_g_5 xcLS1_tailId_g_6 xcLS1_tailId_g_7 xcLS1_tailId_g_8
  rw [rebr_trans_rebrConj_assoc, rebrConj_trans_rebr]
  rw [rebrConj_restation₄ _ _ _ _ (xcLS1_tailId_brS_5 d P Q hP hQ).symm (xcLS1_tailId_brS_6 d P Q hP hQ).symm (xcLS1_tailId_brS_7 d P Q hP hQ).symm]

end TwoDualizableData

end Cattrace
