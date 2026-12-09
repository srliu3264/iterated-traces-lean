import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-! # `XiCtxMergeTools`: two factors in one outer context are one factor

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCtxMergeTools`.

Two consecutive `rebrConj` factors whose cells sit in the same outer context `A … D` — `ctxIso A η D` then `ctxIso A θ D`, with the
target word of `η` and the source word of `θ` braids-equal (`k`) — are one factor whose cell is the composite `η ≪≫ (rebr _ _ k ≪≫ θ)` in
that context: `ctxIso` distributes over `≪≫` (`ctxIso_trans`), `ctxIso` of a `rebr` is a `rebr` (`ctxIso_rebr`), and the bookkeeping
between the two factors merges (`rebr_hom_trans`). `rebrConj_ctx_merge` is the law; `rebrConj_ctx_merge_assoc` the same under a right-nested
continuation `R` (the form `rw` meets in a chain).

Use (the Reorder XR parts, `XiCoreL_ReorderParts_X*`): a run of factors that all act inside a prefix of the word (the slot's ops), after
`rebrConj_ctx'` + `rebrConj_ctx_nest` have put each into the common outer context (`Word.id` … the untouched suffix), merges into ONE factor;
a displaced letter then passes the whole run by a single `rebrConj_exchange_free(')_assoc` instead of one exchange per factor. The same
grouping on both sides of an equation of chains lets `rebrConj_restationₙ` close it without un-grouping.

Written by G2 worker adec (2026-10-27), for the proof of `xL_reorderParts_XE1`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Merge

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- Two factors in the same outer context `A … D` merge into one factor with the composite inner cell. -/
theorem rebrConj_ctx_merge {a a' b' b : Obj B} (A : Word a a') (D : Word b' b) {w₁ w₂ v₁ v₂ : Word a' b'}
    (η : w₁.eval ≅ w₂.eval) (θ : v₁.eval ≅ v₂.eval) (k : w₂.braids = v₁.braids) {x y z : Word a b}
    (h₁ : x.braids = (A.comp (w₁.comp D)).braids) (h₂ : (A.comp (w₂.comp D)).braids = y.braids)
    (h₃ : y.braids = (A.comp (v₁.comp D)).braids) (h₄ : (A.comp (v₂.comp D)).braids = z.braids) :
    rebrConj x y (ctxIso A η D) h₁ h₂ ≪≫ rebrConj y z (ctxIso A θ D) h₃ h₄ =
      rebrConj x z (ctxIso A (η ≪≫ (rebr w₂ v₁ k ≪≫ θ)) D) h₁ h₄ := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, ctxIso_trans, ctxIso_rebr, Category.assoc, rebr_hom_trans_assoc]

/-- `rebrConj_ctx_merge` under a right-nested continuation `R`. -/
theorem rebrConj_ctx_merge_assoc {a a' b' b : Obj B} (A : Word a a') (D : Word b' b) {w₁ w₂ v₁ v₂ : Word a' b'}
    (η : w₁.eval ≅ w₂.eval) (θ : v₁.eval ≅ v₂.eval) (k : w₂.braids = v₁.braids) {x y z : Word a b}
    (h₁ : x.braids = (A.comp (w₁.comp D)).braids) (h₂ : (A.comp (w₂.comp D)).braids = y.braids)
    (h₃ : y.braids = (A.comp (v₁.comp D)).braids) (h₄ : (A.comp (v₂.comp D)).braids = z.braids)
    {Z : a.eval ⟶ b.eval} (R : z.eval ≅ Z) :
    rebrConj x y (ctxIso A η D) h₁ h₂ ≪≫ (rebrConj y z (ctxIso A θ D) h₃ h₄ ≪≫ R) =
      rebrConj x z (ctxIso A (η ≪≫ (rebr w₂ v₁ k ≪≫ θ)) D) h₁ h₄ ≪≫ R := by
  rw [← Iso.trans_assoc, rebrConj_ctx_merge]

end Merge

end BraidedMonoidalBicategory

end Cattrace
