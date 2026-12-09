import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRestationTools

/-! # `XiCoreL_ReorderParts_RD2bProof0`: the 13-factor re-stationing (`xL_rpRD2b_restation₁₃`)

Helper of `xL_reorderParts_RD2b` (G4 worker xlRD2, 2026-10-27): `rebrConj_restation₁₂` (XiRestationTools) extended by one factor, since
RD2b's right side `xL_rpRD2b_U ≪≫ xL_rpRD2b_F1` has 8 + 5 = 13 `rebrConj` factors. Same statement pattern and proof. No `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- A chain of 13 `rebrConj` factors re-stationed at braids-equal intermediate stations `b₁' … b₁₂'`. -/
theorem xL_rpRD2b_restation₁₃ {s t : Obj B} {a c b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ b₁₂ b₁' b₂' b₃' b₄' b₅' b₆' b₇' b₈' b₉' b₁₀' b₁₁' b₁₂' u₁ v₁ u₂ v₂
    u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆ u₇ v₇ u₈ v₈ u₉ v₉ u₁₀ v₁₀ u₁₁ v₁₁ u₁₂ v₁₂ u₁₃ v₁₃ : Word s t} (η₁ : u₁.eval ≅ v₁.eval) (η₂ : u₂.eval ≅ v₂.eval) (η₃ :
    u₃.eval ≅ v₃.eval) (η₄ : u₄.eval ≅ v₄.eval) (η₅ : u₅.eval ≅ v₅.eval) (η₆ : u₆.eval ≅ v₆.eval) (η₇ : u₇.eval ≅ v₇.eval) (η₈ : u₈.eval ≅ v₈.eval)
    (η₉ : u₉.eval ≅ v₉.eval) (η₁₀ : u₁₀.eval ≅ v₁₀.eval) (η₁₁ : u₁₁.eval ≅ v₁₁.eval) (η₁₂ : u₁₂.eval ≅ v₁₂.eval) (η₁₃ : u₁₃.eval ≅ v₁₃.eval) {h₁ :
    a.braids = u₁.braids} {h₂ : v₁.braids = b₁.braids} {h₃ : b₁.braids = u₂.braids} {h₄ : v₂.braids = b₂.braids} {h₅ : b₂.braids = u₃.braids} {h₆ :
    v₃.braids = b₃.braids} {h₇ : b₃.braids = u₄.braids} {h₈ : v₄.braids = b₄.braids} {h₉ : b₄.braids = u₅.braids} {h₁₀ : v₅.braids = b₅.braids} {h₁₁ :
    b₅.braids = u₆.braids} {h₁₂ : v₆.braids = b₆.braids} {h₁₃ : b₆.braids = u₇.braids} {h₁₄ : v₇.braids = b₇.braids} {h₁₅ : b₇.braids = u₈.braids}
    {h₁₆ : v₈.braids = b₈.braids} {h₁₇ : b₈.braids = u₉.braids} {h₁₈ : v₉.braids = b₉.braids} {h₁₉ : b₉.braids = u₁₀.braids} {h₂₀ : v₁₀.braids =
    b₁₀.braids} {h₂₁ : b₁₀.braids = u₁₁.braids} {h₂₂ : v₁₁.braids = b₁₁.braids} {h₂₃ : b₁₁.braids = u₁₂.braids} {h₂₄ : v₁₂.braids = b₁₂.braids} {h₂₅ :
    b₁₂.braids = u₁₃.braids} {h₂₆ : v₁₃.braids = c.braids} (k₁ : b₁.braids = b₁'.braids) (k₂ : b₂.braids = b₂'.braids) (k₃ : b₃.braids = b₃'.braids)
    (k₄ : b₄.braids = b₄'.braids) (k₅ : b₅.braids = b₅'.braids) (k₆ : b₆.braids = b₆'.braids) (k₇ : b₇.braids = b₇'.braids) (k₈ : b₈.braids =
    b₈'.braids) (k₉ : b₉.braids = b₉'.braids) (k₁₀ : b₁₀.braids = b₁₀'.braids) (k₁₁ : b₁₁.braids = b₁₁'.braids) (k₁₂ : b₁₂.braids = b₁₂'.braids) :
    rebrConj a b₁ η₁ h₁ h₂ ≪≫ (rebrConj b₁ b₂ η₂ h₃ h₄ ≪≫ (rebrConj b₂ b₃ η₃ h₅ h₆ ≪≫ (rebrConj b₃ b₄ η₄ h₇ h₈ ≪≫ (rebrConj b₄ b₅ η₅ h₉ h₁₀ ≪≫
      (rebrConj b₅ b₆ η₆ h₁₁ h₁₂ ≪≫ (rebrConj b₆ b₇ η₇ h₁₃ h₁₄ ≪≫ (rebrConj b₇ b₈ η₈ h₁₅ h₁₆ ≪≫ (rebrConj b₈ b₉ η₉ h₁₇ h₁₈ ≪≫ (rebrConj b₉ b₁₀ η₁₀ h₁₉
      h₂₀ ≪≫ (rebrConj b₁₀ b₁₁ η₁₁ h₂₁ h₂₂ ≪≫ (rebrConj b₁₁ b₁₂ η₁₂ h₂₃ h₂₄ ≪≫ (rebrConj b₁₂ c η₁₃ h₂₅ h₂₆)))))))))))) =
      rebrConj a b₁' η₁ h₁ (h₂.trans k₁) ≪≫ (rebrConj b₁' b₂' η₂ (k₁.symm.trans h₃) (h₄.trans k₂) ≪≫ (rebrConj b₂' b₃' η₃ (k₂.symm.trans h₅) (h₆.trans
        k₃) ≪≫ (rebrConj b₃' b₄' η₄ (k₃.symm.trans h₇) (h₈.trans k₄) ≪≫ (rebrConj b₄' b₅' η₅ (k₄.symm.trans h₉) (h₁₀.trans k₅) ≪≫ (rebrConj b₅' b₆' η₆
        (k₅.symm.trans h₁₁) (h₁₂.trans k₆) ≪≫ (rebrConj b₆' b₇' η₇ (k₆.symm.trans h₁₃) (h₁₄.trans k₇) ≪≫ (rebrConj b₇' b₈' η₈ (k₇.symm.trans h₁₅)
        (h₁₆.trans k₈) ≪≫ (rebrConj b₈' b₉' η₉ (k₈.symm.trans h₁₇) (h₁₈.trans k₉) ≪≫ (rebrConj b₉' b₁₀' η₁₀ (k₉.symm.trans h₁₉) (h₂₀.trans k₁₀) ≪≫
        (rebrConj b₁₀' b₁₁' η₁₁ (k₁₀.symm.trans h₂₁) (h₂₂.trans k₁₁) ≪≫ (rebrConj b₁₁' b₁₂' η₁₂ (k₁₁.symm.trans h₂₃) (h₂₄.trans k₁₂) ≪≫ (rebrConj b₁₂'
        c η₁₃ (k₁₂.symm.trans h₂₅) h₂₆)))))))))))) := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

end BraidedMonoidalBicategory

end Cattrace
