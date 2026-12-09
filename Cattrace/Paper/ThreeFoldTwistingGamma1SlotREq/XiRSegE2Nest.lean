import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegE2ShufWords
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegE2NatR
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiTlSplitTools

/-! # XiRSegE2Nest — `xrs_E2_R3` (rc3's frame, flat whisker by `5 6 1 7 8 2 9`) is `9 ◁ S₁(3,4;10)` in rc4's frame (G3 a7c52, 2026-10-27)

Both are the seven nested whiskers `tlW 5 (… (tlW 9 (hexSVar₁W 3 4 10)))` in braids-equal frames: the flat side by `xLal_tl_nest₇` (XiTlSplitTools)
after padding the `wlIso` into the context (`rebrConj_self`, `rebrConj_wl_pad`, `rebrConj_tlW`, `rebrConj_tlW_ctx`, `ctxIso_rebrConj`,
`rebrConj_conj`, `rebrConj_ctx_nest`), the block side by the splits `xLal_tl_split₀ … ₄` (XiCoreL_AlignTools, AlignTools2). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option maxHeartbeats 4000000 in
/-- `9 ◁ S₁(3,4;10)` in rc4's frame, between `A₄` and `W8`, is `xrs_E2_R3`. -/
theorem xrs_E2_nest (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :
    rebrConj (xrs_E2_A4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xrs_E2_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso ((xrs_E2_preE X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp ((xrs_E2_uE X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (xrs_E2_midE X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (tlW ((Obj.atom X₅).tensor ((Obj.atom X₆).tensor ((Obj.atom X₁).tensor ((Obj.atom X₇).tensor ((Obj.atom X₈).tensor (Obj.atom X₂)))))) (tlW (Obj.atom X₉) (hexSVar₁W (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)))) (xrs_E2_postE X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) = xrs_E2_R3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := by
  symm
  unfold xrs_E2_R3
  rw [show (wlIso (Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)) (hexSVar₁W (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)) : _ ≅ _) =
      rebrConj ((Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)).comp (Word.braid ((Obj.atom X₃).tensor (Obj.atom X₄)) (Obj.atom X₁₀))) ((Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)).comp (wS₁Tgt (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀))) (wlIso (Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)) (hexSVar₁W (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀))) (id rfl) (id rfl)
      from (rebrConj_self _).symm]
  rw [rebrConj_wl_pad, rebrConj_tlW, rebrConj_tlW_ctx, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [xLal_tl_nest₇ (hexSVar₁W (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)) (Obj.atom X₅) (Obj.atom X₆) (Obj.atom X₁) (Obj.atom X₇) (Obj.atom X₈) (Obj.atom X₂) (Obj.atom X₉) (xrs_E2_preX X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xrs_E2_postX X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xrs_E2_preN X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xrs_E2_postN X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])]
  rw [xLal_tl_split₀, xLal_tl_split₁, xLal_tl_split₂, xLal_tl_split₃, xLal_tl_split₄]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]

end TwoDualizableData
end Cattrace
