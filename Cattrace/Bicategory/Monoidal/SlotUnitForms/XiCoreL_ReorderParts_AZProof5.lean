import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_ReorderParts_AZProof3

/-! # `XiCoreL_ReorderParts_AZProof5`: the tail `B2 B16 B17 B18 B19 B20` of the slot chain is the core's `AZ#1 … AZ#6`
(G2 aed0). The six factors have the same atoms and the same pre-contexts (definitionally); the post-contexts and the stations differ only
in the bracketing of the `s4^Z` letter (`⟦((Zb) (2 3 4)) ▷ 9⟧` written with the bundle re-nested in the slot words) — equal braids. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Braids

variable {B : Type u}

theorem xL_rpAZp_brS4V1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZ_S4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_rpAZp_brpost4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_spost4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xL_rpAZp_cpost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_rpAZp_brpost5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_spost5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xL_rpAZp_cpost2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_rpAZp_brpost6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_spost6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xL_rpAZp_cpost3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_rpAZp_brpost7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_spost7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xL_rpAZp_cpost4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_rpAZp_brpost8 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_spost8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xL_rpAZp_cpost5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xL_rpAZp_brpost9 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : (xL_rpAZp_spost9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids = (xL_rpAZp_cpost6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Braids

section Tail

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The tail of the slot chain is the core's `xcLAZ_slot` after its first factor, up to the bookkeeping `rebr` of the stations. -/
theorem xL_rpAZp_tail (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) :
    xL_rpAZp_sF4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_sF5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_sF6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_sF7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_sF8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_sF9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ =
      rebr (xL_rpAZ_S4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xcLAZ_V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_brS4V1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) ≪≫
        (xL_rpAZp_cF1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ xL_rpAZp_cF6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  dsimp only [xL_rpAZp_sF4, xL_rpAZp_sF5, xL_rpAZp_sF6, xL_rpAZp_sF7, xL_rpAZp_sF8, xL_rpAZp_sF9,
    xL_rpAZp_cF1, xL_rpAZp_cF2, xL_rpAZp_cF3, xL_rpAZp_cF4, xL_rpAZp_cF5, xL_rpAZp_cF6]
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (hexSVar₁W (X₅.tensor (X₆.tensor X₇)) X₄ X₃) (X₉.tensor (X₈.tensor X₁₀))))) (xL_rpAZp_cpre1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (xL_rpAZp_brpost4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  rw [rebrConj_ctx' (icW' (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.braid X₄ X₃)))))) (((Word.assocInv X₈ X₉ X₁₀).comp (Word.whiskerR (Word.braid X₈ X₉) X₁₀)).comp (Word.assoc X₉ X₈ X₁₀))) (xL_rpAZp_cpre2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (xL_rpAZp_brpost5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (hexSVar₁W X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xL_rpAZp_cpre3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (xL_rpAZp_brpost6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (ybW' X₄ X₃ (X₅.tensor (X₆.tensor X₇))).symm (X₈.tensor (X₉.tensor X₁₀))))) (xL_rpAZp_cpre4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (xL_rpAZp_brpost7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (hexSVar₁W X₃ X₄ (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))) (xL_rpAZp_cpre5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (xL_rpAZp_brpost8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  rw [rebrConj_ctx' (tlW X₁ (tlW X₂ (trW (nuW X₃ X₄) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))) (xL_rpAZp_cpre6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (xL_rpAZp_cpost6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) rfl (xL_rpAZp_brpost9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

end Tail

end TwoDualizableData

end Cattrace
