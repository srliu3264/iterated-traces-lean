import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof7
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof5

/-! # `XiCoreL_ReorderParts_AZProof9`: the slot's three interchange factors in the normal form (G2 aed0, for `xL_reorderParts_AZ`) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option linter.unusedSimpArgs false in
/-- The slot's `B13` (= `icW' (1|2|⟦3▷4⟧) (5|6|7|G1)`) as the core's interchange of `⟦3▷4⟧ ▷ Zb` with `G1` (`xL_rpAZp_br1`), context aligned. -/
theorem xL_rpAZp_f1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_sF1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = rebrConj (xL_rpAZ_S1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZ_S2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_l2s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_l2t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  dsimp only [xL_rpAZp_sF1]
  rw [xL_rpAZp_br1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (xL_rpAZp_spre1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_spost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _ _ _,
    rebrConj_ctx' (icW' (xL_rpAZp_d2 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nP1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_nQ1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The slot's `B14` (`icW' (4 ◁ ⟦3▷Zb⟧ ⊙ associators) G1`): the associators into the context (`rebrConj_icW'_post_free`), context aligned. -/
theorem xL_rpAZp_f2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_sF2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = rebrConj (xL_rpAZ_S2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZ_S3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_l3s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_l3t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  dsimp only [xL_rpAZp_sF2]
  rw [rebrConj_icW'_post_free (xL_rpAZp_spre2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_e12 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_spost2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl _,
    rebrConj_ctx' (icW' (xL_rpAZp_d4 X₁ X₂ X₃ X₄ X₅ X₆ X₇) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_nP2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_nQ2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The slot's `B15` (`G1` past `G2b^Z`) with the station change `S4 → V1` absorbed, context aligned to the exchanged core factor. -/
theorem xL_rpAZp_f3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_sF3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ rebr (xL_rpAZ_S4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_brS4V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) =
      rebrConj (xL_rpAZ_S3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (icW' (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)) (xL_rpAZp_nQ3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_l4s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_l4t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  dsimp only [xL_rpAZp_sF3]
  rw [rebrConj_trans_rebr, rebrConj_ctx' (icW' (xL_rpAZp_u3 X₁ X₂ X₄ X₅ X₆ X₇) (xL_rpAZp_v3 X₃ X₈ X₉ X₁₀)) (xL_rpAZp_nP3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_nQ3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end

end TwoDualizableData

end Cattrace
