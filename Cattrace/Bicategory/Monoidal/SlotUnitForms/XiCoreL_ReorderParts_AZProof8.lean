import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof7

/-! # `XiCoreL_ReorderParts_AZProof8`: the slot's hexagon factor in the normal form (G2 aed0, for `xL_reorderParts_AZ`) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

set_option linter.unusedSimpArgs false in
/-- The slot's `B1` hexagon factor (`HR` of `G2a^Z` under `1 2`, whiskered by the moved `G1`) as `trW ζ t'` in the normal-form context
(C7 twice: `rebrConj_tl_tr_swap_under`, `rebrConj_tl_tr_swap`; then the context aligned). -/
theorem xL_rpAZp_f0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_sF0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = rebrConj (xL_rW0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZ_S1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ctxIso (xL_rpAZp_nP0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (trW (tlW X₁ (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (X₉.tensor (X₈.tensor X₁₀))) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (xL_rpAZp_l1s X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_l1t X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  dsimp only [xL_rpAZp_sF0]
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₈.tensor X₁₀))))) (((xL_rpAZp_spre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.whiskerL X₁ ((Word.id (((X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))).tensor (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.assoc X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀)))))) ((Word.whiskerL X₁ (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp (xL_rpAZp_spost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _,
    ← rebrConj_tl_tr_swap_under (η := (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇)))) X₁ X₂ (X₉.tensor (X₈.tensor X₁₀)) ((xL_rpAZp_spre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀))))) (Word.id (((X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))))).tensor (X₉.tensor (X₈.tensor X₁₀)))) (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₉.tensor (X₈.tensor X₁₀))))) (xL_rpAZp_spost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _,
    rebrConj_ctx' (tlW X₁ (trW (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀)))) ((((xL_rpAZp_spre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₉.tensor (X₈.tensor X₁₀)))).comp (Word.assoc X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₉.tensor (X₈.tensor X₁₀)))) ((Word.whiskerL X₁ ((Word.assoc X₂ ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (xL_rpAZp_spost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _,
    ← rebrConj_tl_tr_swap (η := tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇)))) X₁ (X₉.tensor (X₈.tensor X₁₀)) (((xL_rpAZp_spre0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL X₁ (Word.assocInv X₂ (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀))))).comp (Word.assocInv X₁ (X₂.tensor (X₃.tensor (X₄.tensor (X₅.tensor (X₆.tensor X₇))))) (X₉.tensor (X₈.tensor X₁₀)))) ((Word.whiskerL X₁ ((Word.assoc X₂ ((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.id (X₂.tensor (((X₄.tensor (X₅.tensor (X₆.tensor X₇))).tensor X₃).tensor (X₉.tensor (X₈.tensor X₁₀))))))).comp (xL_rpAZp_spost0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _ _,
    rebrConj_ctx' (trW (tlW X₁ (tlW X₂ (hexRVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))))) (X₉.tensor (X₈.tensor X₁₀))) (xL_rpAZp_nP0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_nQ0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) _ _]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end

end TwoDualizableData

end Cattrace
