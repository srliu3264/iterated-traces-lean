import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegE2ProofWords
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option linter.unusedSimpArgs false

/-- The 10-part's HS BEFORE the `(2 9)` interchange (`η` on `v` under `s`, `u ▷ t'` after), in rc3's frame. -/
noncomputable def xrs_E2_R3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :
    (xrs_E2_C3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (xrs_E2_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  rebrConj (xrs_E2_C3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xrs_E2_W8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ctxIso (xrs_E2_preR X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
      (tlW ((Obj.atom X₅).tensor ((Obj.atom X₆).tensor ((Obj.atom X₁).tensor ((Obj.atom X₇).tensor ((Obj.atom X₈).tensor ((Obj.atom X₂).tensor (Obj.atom X₉)))))))
        (wlIso (Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀)) (hexSVar₁W (Obj.atom X₃) (Obj.atom X₄) (Obj.atom X₁₀))))
      ((Word.whiskerR (xrs_E2_u9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) ((Obj.atom X₁₀).tensor ((Obj.atom X₃).tensor (Obj.atom X₄)))).comp (xrs_E2_postR X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])

set_option maxHeartbeats 4000000 in
/-- natR: γ₁'s `IC₁₅₁ ; S₁(3,4;10)` (rc3⁻¹ ; rc2⁻¹, in rebrConj form) is the chain's `S₁(3,4;10) ; IC(⟦2▷9⟧, split)` (`icW_natural_right_rebrConj`). -/
theorem xrs_E2_natR (d : TwoDualizableData A) :
    rebrConj (xrs_E2_C3 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A3 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A) (icW' (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (((Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)))) (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) ≪≫
      rebrConj (xrs_E2_C2p A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_preS A d.dual A d.dual A d.dual A d.dual d.dual A) (tlW ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (xrs_E2_postS A d.dual A d.dual A d.dual A d.dual d.dual A))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) =
    xrs_E2_R3 A d.dual A d.dual A d.dual A d.dual d.dual A ≪≫
      rebrConj (xrs_E2_W8 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_W9 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_pre9 A d.dual A d.dual A d.dual A d.dual d.dual A) (icW' (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_v9 A d.dual A d.dual A d.dual A d.dual d.dual A)) (xrs_E2_post9 A d.dual A d.dual A d.dual A d.dual d.dual A))
        (xrs_E2_h9a A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_h9b A d.dual A d.dual A d.dual A d.dual d.dual A) := by
  -- the natural-right square at (u, v, v' = v[braid ↦ wS₁Tgt]) with the stations A3 (u-first) → C3 (v-first) → W8 and A3 → A2 → W8
  have key := icW_natural_right_rebrConj (pre := xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A) (u := xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (η := (wlIso (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))))
    (post := xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A) (A := xrs_E2_A3 A d.dual A d.dual A d.dual A d.dual d.dual A) (M := xrs_E2_C3 A d.dual A d.dual A d.dual A d.dual d.dual A) (M' := xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A) (C := xrs_E2_W8 A d.dual A d.dual A d.dual A d.dual d.dual A)
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
  -- the HS after the interchange in a0426's frame equals the lemma's framing of it
  have zframe : rebrConj (xrs_E2_C2p A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_preS A d.dual A d.dual A d.dual A d.dual d.dual A) (tlW ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (xrs_E2_postS A d.dual A d.dual A d.dual A d.dual d.dual A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) =
      rebrConj (xrs_E2_A3 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso ((xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A).comp (Word.whiskerR (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (tlW ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (wlIso (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))) (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) := by
    symm
    rw [show (wlIso (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) : _ ≅ _) =
        rebrConj ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A))) ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)).comp (wS₁Tgt (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))
          (wlIso (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (id rfl) (id rfl) from (rebrConj_self _).symm]
    rw [rebrConj_wl_pad, rebrConj_tlW, rebrConj_tlW_ctx, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
    rw [rebrConj_ctx (tlW ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (((xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A).comp (Word.whiskerR (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.whiskerL ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A)))) (xrs_E2_preS A d.dual A d.dual A d.dual A d.dual d.dual A) ((Word.whiskerL ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (Word.id ((Obj.atom A).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))).comp (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A)) (xrs_E2_postS A d.dual A d.dual A d.dual A d.dual d.dual A) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])]
  rw [zframe]
  -- Iso algebra: from X ≪≫ Y = Z ≪≫ W derive X⁻¹ ≪≫ Z = Y ≪≫ W⁻¹, with X⁻¹ = the icW' factor and W⁻¹ = the chain's icW' factor
  have hX : rebrConj (xrs_E2_C3 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A3 A d.dual A d.dual A d.dual A d.dual d.dual A) (ctxIso (xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A) (icW' (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (((Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)))) (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) =
      (rebrConj (xrs_E2_A3 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_C3 A d.dual A d.dual A d.dual A d.dual d.dual A) (ctxIso (xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A) (icW (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (((Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)))) (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])).symm := by
    rw [rebrConj_symm, ctxIso_symm, icW_symm]
  have hW : rebrConj (xrs_E2_W8 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_W9 A d.dual A d.dual A d.dual A d.dual d.dual A) (ctxIso (xrs_E2_pre9 A d.dual A d.dual A d.dual A d.dual d.dual A) (icW' (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_v9 A d.dual A d.dual A d.dual A d.dual d.dual A)) (xrs_E2_post9 A d.dual A d.dual A d.dual A d.dual d.dual A)) (xrs_E2_h9a A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_h9b A d.dual A d.dual A d.dual A d.dual d.dual A) =
      (rebrConj (xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_W8 A d.dual A d.dual A d.dual A d.dual d.dual A) (ctxIso (xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A) (icW (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_v9 A d.dual A d.dual A d.dual A d.dual d.dual A)) (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])).symm := by
    rw [rebrConj_symm, ctxIso_symm, icW_symm]
  rw [hX, hW]
  ext
  have h := congrArg Iso.hom key
  simp only [Iso.trans_hom] at h
  simp only [Iso.trans_hom, Iso.symm_hom, xrs_E2_R3]
  rw [← Iso.eq_inv_comp] at h
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `xrs_E2_natR` under a right-nested continuation. -/
theorem xrs_E2_natR_assoc (d : TwoDualizableData A) {Z : _} (R : (xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A).eval ≅ Z) :
    rebrConj (xrs_E2_C3 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A3 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_preR A d.dual A d.dual A d.dual A d.dual d.dual A) (icW' (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (((Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))).comp (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)))) (xrs_E2_postR A d.dual A d.dual A d.dual A d.dual d.dual A))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) ≪≫
      (rebrConj (xrs_E2_C2p A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_A2 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_preS A d.dual A d.dual A d.dual A d.dual d.dual A) (tlW ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))))))) (hexSVar₁W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A))) (xrs_E2_postS A d.dual A d.dual A d.dual A d.dual d.dual A))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append]) ≪≫ R) =
    xrs_E2_R3 A d.dual A d.dual A d.dual A d.dual d.dual A ≪≫
      (rebrConj (xrs_E2_W8 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_W9 A d.dual A d.dual A d.dual A d.dual d.dual A)
        (ctxIso (xrs_E2_pre9 A d.dual A d.dual A d.dual A d.dual d.dual A) (icW' (xrs_E2_u9 A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_v9 A d.dual A d.dual A d.dual A d.dual d.dual A)) (xrs_E2_post9 A d.dual A d.dual A d.dual A d.dual d.dual A))
        (xrs_E2_h9a A d.dual A d.dual A d.dual A d.dual d.dual A) (xrs_E2_h9b A d.dual A d.dual A d.dual A d.dual d.dual A) ≪≫ R) := by
  rw [← Iso.trans_assoc, xrs_E2_natR d, Iso.trans_assoc]

end TwoDualizableData
end Cattrace
