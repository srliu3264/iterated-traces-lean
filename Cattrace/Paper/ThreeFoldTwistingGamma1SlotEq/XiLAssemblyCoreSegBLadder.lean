import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBShapes

/-! # `XiLAssemblyCoreSegBLadder`: the abstract ladder of SEG-B

G2 hand (hand-off from the G3 left holder), 2026-10-31; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBLadder` (prefix `xlc_`; no `sorry`). The 37 left
steps of the reordered chain against the 14 factors of `xlc_carryT`, `xlc_segIC`, the frame `rebr`, the three passes of `(xlc_c7ToEnd …)⁻¹` and the
end regrouping `(xlc_regroup39)⁻¹`, over abstract isos, glued by `xlc_glue` (SEG-A), `xlc_glue10`, `xlc_glue2x2`, `xlc_glueEnd1` (`…SegBShapes`). -/

universe v u

open CategoryTheory

namespace Cattrace
namespace TwoDualizableData

variable {D : Type u} [Category.{v} D]

/-- **The whole ladder of SEG-B in one lemma** (abstract isos of the hom-category; the hypotheses are the start identification, the twelve pass
squares, the three block squares and the end square): instantiated by one `exact` in `xlc_segB`, so that the big concrete terms are traversed once. -/
theorem xlc_segB_ladder {A₀ X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ X₁₁ X₁₂ X₁₃ X₁₄ X₁₅ X₁₆ X₁₇ X₁₈ X₁₉ X₂₀ X₂₁ X₂₂ X₂₃ X₂₄ X₂₅ X₂₆ X₂₇ X₂₈ X₂₉ X₃₀ X₃₁ X₃₂ X₃₃ X₃₄ X₃₅ X₃₆ X₃₇ Y₀ Y₁ Y₂ Y₃ Y₁₃ Y₁₄ Y₁₅ Y₁₆ Y₁₇ Y₁₈ Y₁₉ Y₂₀ Y₂₁ Y₂₂ Y₃₂ Y₃₃ Y₃₄ Y₃₇ : D}
    (o : X₀ ≅ A₀) (w : A₀ ≅ Y₀) {ρ₀ : X₀ ≅ Y₀} (h₀ : o ≪≫ w = ρ₀)
    {L₁ : X₀ ≅ X₁} {L₂ : X₁ ≅ X₂} {L₃ : X₂ ≅ X₃} {L₄ : X₃ ≅ X₄} {L₅ : X₄ ≅ X₅} {L₆ : X₅ ≅ X₆} {L₇ : X₆ ≅ X₇} {L₈ : X₇ ≅ X₈} {L₉ : X₈ ≅ X₉} {L₁₀ : X₉ ≅ X₁₀} {L₁₁ : X₁₀ ≅ X₁₁} {L₁₂ : X₁₁ ≅ X₁₂} {L₁₃ : X₁₂ ≅ X₁₃} {L₁₄ : X₁₃ ≅ X₁₄} {L₁₅ : X₁₄ ≅ X₁₅} {L₁₆ : X₁₅ ≅ X₁₆} {L₁₇ : X₁₆ ≅ X₁₇} {L₁₈ : X₁₇ ≅ X₁₈} {L₁₉ : X₁₈ ≅ X₁₉} {L₂₀ : X₁₉ ≅ X₂₀} {L₂₁ : X₂₀ ≅ X₂₁} {L₂₂ : X₂₁ ≅ X₂₂} {L₂₃ : X₂₂ ≅ X₂₃} {L₂₄ : X₂₃ ≅ X₂₄} {L₂₅ : X₂₄ ≅ X₂₅} {L₂₆ : X₂₅ ≅ X₂₆} {L₂₇ : X₂₆ ≅ X₂₇} {L₂₈ : X₂₇ ≅ X₂₈} {L₂₉ : X₂₈ ≅ X₂₉} {L₃₀ : X₂₉ ≅ X₃₀} {L₃₁ : X₃₀ ≅ X₃₁} {L₃₂ : X₃₁ ≅ X₃₂} {L₃₃ : X₃₂ ≅ X₃₃} {L₃₄ : X₃₃ ≅ X₃₄} {L₃₅ : X₃₄ ≅ X₃₅} {L₃₆ : X₃₅ ≅ X₃₆} {L₃₇ : X₃₆ ≅ X₃₇} {ρ₁ : X₁ ≅ Y₁} {F₁ : Y₀ ≅ Y₁} {ρ₂ : X₂ ≅ Y₂} {F₂ : Y₁ ≅ Y₂} {ρ₃ : X₃ ≅ Y₃} {F₃ : Y₂ ≅ Y₃} {ρ₁₃ : X₁₃ ≅ Y₁₃} {F₄ : Y₃ ≅ Y₁₃} {ρ₁₄ : X₁₄ ≅ Y₁₄} {F₅ : Y₁₃ ≅ Y₁₄} {ρ₁₅ : X₁₅ ≅ Y₁₅} {F₆ : Y₁₄ ≅ Y₁₅} {ρ₁₆ : X₁₆ ≅ Y₁₆} {F₇ : Y₁₅ ≅ Y₁₆} {ρ₁₇ : X₁₇ ≅ Y₁₇} {F₈ : Y₁₆ ≅ Y₁₇} {ρ₁₈ : X₁₈ ≅ Y₁₈} {F₉ : Y₁₇ ≅ Y₁₈} {ρ₁₉ : X₁₉ ≅ Y₁₉} {F₁₀ : Y₁₈ ≅ Y₁₉} {ρ₂₀ : X₂₀ ≅ Y₂₀} {F₁₁ : Y₁₉ ≅ Y₂₀} {ρ₂₁ : X₂₁ ≅ Y₂₁} {F₁₂ : Y₂₀ ≅ Y₂₁} {ρ₂₂ : X₂₂ ≅ Y₂₂} {F₁₃ : Y₂₁ ≅ Y₂₂} {ρ₃₂ : X₃₂ ≅ Y₃₂} {F₁₄ : Y₂₂ ≅ Y₃₂} {ρ₃₄ : X₃₄ ≅ Y₃₄} {IC : Y₃₂ ≅ Y₃₃} {FR : Y₃₃ ≅ Y₃₄} {RG : X₃₇ ≅ Y₃₇} {C7s : Y₃₄ ≅ Y₃₇}
    (h₁ : L₁ ≪≫ ρ₁ = ρ₀ ≪≫ F₁) (h₂ : L₂ ≪≫ ρ₂ = ρ₁ ≪≫ F₂) (h₃ : L₃ ≪≫ ρ₃ = ρ₂ ≪≫ F₃) (hsrc : L₄ ≪≫ L₅ ≪≫ L₆ ≪≫ L₇ ≪≫ L₈ ≪≫ L₉ ≪≫ L₁₀ ≪≫ L₁₁ ≪≫ L₁₂ ≪≫ L₁₃ ≪≫ ρ₁₃ = ρ₃ ≪≫ F₄) (h₁₄ : L₁₄ ≪≫ ρ₁₄ = ρ₁₃ ≪≫ F₅) (h₁₅ : L₁₅ ≪≫ ρ₁₅ = ρ₁₄ ≪≫ F₆) (h₁₆ : L₁₆ ≪≫ ρ₁₆ = ρ₁₅ ≪≫ F₇) (h₁₇ : L₁₇ ≪≫ ρ₁₇ = ρ₁₆ ≪≫ F₈) (h₁₈ : L₁₈ ≪≫ ρ₁₈ = ρ₁₇ ≪≫ F₉) (h₁₉ : L₁₉ ≪≫ ρ₁₉ = ρ₁₈ ≪≫ F₁₀) (h₂₀ : L₂₀ ≪≫ ρ₂₀ = ρ₁₉ ≪≫ F₁₁) (h₂₁ : L₂₁ ≪≫ ρ₂₁ = ρ₂₀ ≪≫ F₁₂) (h₂₂ : L₂₂ ≪≫ ρ₂₂ = ρ₂₁ ≪≫ F₁₃) (hbox : L₂₃ ≪≫ L₂₄ ≪≫ L₂₅ ≪≫ L₂₆ ≪≫ L₂₇ ≪≫ L₂₈ ≪≫ L₂₉ ≪≫ L₃₀ ≪≫ L₃₁ ≪≫ L₃₂ ≪≫ ρ₃₂ = ρ₂₂ ≪≫ F₁₄) (hic : L₃₃ ≪≫ L₃₄ ≪≫ ρ₃₄ = ρ₃₂ ≪≫ IC ≪≫ FR) (hend : L₃₅ ≪≫ L₃₆ ≪≫ L₃₇ ≪≫ RG = ρ₃₄ ≪≫ C7s) :
    L₁ ≪≫ L₂ ≪≫ L₃ ≪≫ L₄ ≪≫ L₅ ≪≫ L₆ ≪≫ L₇ ≪≫ L₈ ≪≫ L₉ ≪≫ L₁₀ ≪≫ L₁₁ ≪≫ L₁₂ ≪≫ L₁₃ ≪≫ L₁₄ ≪≫ L₁₅ ≪≫ L₁₆ ≪≫ L₁₇ ≪≫ L₁₈ ≪≫ L₁₉ ≪≫ L₂₀ ≪≫ L₂₁ ≪≫ L₂₂ ≪≫ L₂₃ ≪≫ L₂₄ ≪≫ L₂₅ ≪≫ L₂₆ ≪≫ L₂₇ ≪≫ L₂₈ ≪≫ L₂₉ ≪≫ L₃₀ ≪≫ L₃₁ ≪≫ L₃₂ ≪≫ L₃₃ ≪≫ L₃₄ ≪≫ L₃₅ ≪≫ L₃₆ ≪≫ L₃₇ =
      o ≪≫ w ≪≫ (F₁ ≪≫ F₂ ≪≫ F₃ ≪≫ F₄ ≪≫ F₅ ≪≫ F₆ ≪≫ F₇ ≪≫ F₈ ≪≫ F₉ ≪≫ F₁₀ ≪≫ F₁₁ ≪≫ F₁₂ ≪≫ F₁₃ ≪≫ F₁₄) ≪≫ IC ≪≫ FR ≪≫ C7s ≪≫ RG.symm := by
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc o w, h₀]
  exact xlc_glue h₁ (xlc_glue h₂ (xlc_glue h₃ (xlc_glue10 hsrc (xlc_glue h₁₄ (xlc_glue h₁₅ (xlc_glue h₁₆ (xlc_glue h₁₇ (xlc_glue h₁₈ (xlc_glue h₁₉ (xlc_glue h₂₀ (xlc_glue h₂₁ (xlc_glue h₂₂ (xlc_glue10 hbox (xlc_glue2x2 hic (xlc_glueEnd3 hend)))))))))))))))

end TwoDualizableData
end Cattrace
