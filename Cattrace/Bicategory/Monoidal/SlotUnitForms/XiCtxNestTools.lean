import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc

/-! # `XiCtxNestTools`: a composite context, read as a context inside a context

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCtxNestTools`.

`rebrConj_ctx_nest` (MergeAssoc, (C2)) flattens `ctxIso a₁ (ctxIso b₁ η c₁) d₁` into `ctxIso (a₁.comp b₁) η (c₁.comp d₁)`; its proof terms
on the flattened side are `h.trans (braids_nest …)`, so it cannot be used right to left by `rw` on a factor whose proofs are arbitrary.
`rebrConj_ctx_unnest` is the same law stated in the other direction with free proofs on the flattened side: the factor
`rebrConj x y (ctxIso (A.comp b₁) η (c₁.comp D)) h₁ h₂` is `rebrConj x y (ctxIso A (ctxIso b₁ η c₁) D) …`. It puts a factor whose cell acts
inside a prefix of the word into the common outer context `A … D` of its neighbours, after which `rebrConj_ctx_merge` (XiCtxMergeTools)
merges them into one factor.

Written by G2 worker adec (2026-10-27), for the proof of `xL_reorderParts_XE1`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Unnest

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- A composite context `(A ⊙ b₁) … (c₁ ⊙ D)` read as the context `b₁ … c₁` inside the context `A … D` (`rebrConj_ctx_nest` right to
left, with free proofs on the composite side). -/
theorem rebrConj_ctx_unnest {a a₂ m n b₂ b : Obj B} (A : Word a a₂) (b₁ : Word a₂ m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (c₁ : Word n b₂) (D : Word b₂ b) {x y : Word a b}
    (h₁ : x.braids = ((A.comp b₁).comp (ws.comp (c₁.comp D))).braids) (h₂ : ((A.comp b₁).comp (wt.comp (c₁.comp D))).braids = y.braids) :
    rebrConj x y (ctxIso (A.comp b₁) η (c₁.comp D)) h₁ h₂ =
      rebrConj x y (ctxIso A (ctxIso b₁ η c₁) D) (h₁.trans (braids_nest A b₁ ws c₁ D).symm) ((braids_nest A b₁ wt c₁ D).trans h₂) :=
  (rebrConj_ctx_nest η A b₁ c₁ D _ _).symm

end Unnest

end BraidedMonoidalBicategory

end Cattrace
