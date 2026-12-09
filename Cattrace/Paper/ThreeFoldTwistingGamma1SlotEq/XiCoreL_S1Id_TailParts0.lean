import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TransportBraidCell

/-! # `XiCoreL_S1Id_TailParts0`: refining the pair strand — the refined reading of a hole-word, and one factor of the chain

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (stage (C) of a652's plan: `xcLS1_cellH d (A ⊗ d.dual)`, the s1-extraction
chain with the pair `u = (A, A*)` filled as ONE strand, against `xcLS1_chainLHS`, the same chain on the ten strands).

The two readings of a hole-word `w` — `Word.fill (A ⊗ A*) w` (one strand) and `xcLS1_tail_S d w = (w.subst (atom A ⊗ atom A*)).fill A`
(two strands) — are different words with different endpoints, but their 1-cells are the same up to the 0-cell equalities
`Obj.eval_fill_subst` (`tbc_eval_fill_subst`, TransportBraidCell), and the bookkeeping `rebr`s between them agree by `rebr_subst`
(ThreeFoldBraidCompat.Words, the HEq bridge of the bookkeeping node, beside `rebr` and `rebr_transport`). `xcLS1_tail_factor_heq`
makes the comparison of one `rebrConj` factor GENERIC in the words, with G3's HEq congruences `tbc_heq_isoTrans`,
`tbc_heq_whiskerLeftIso`, `tbc_heq_whiskerRightIso`: the pieces `XiCoreL_S1Id_TailParts1 … 4` apply it once per factor and never
unfold a word (a direct `rfl`/`eq_of_heq` on the concrete words costs ≈ 6 s per word — the unifier backtracks at the hole mismatch
on every node of `Word.eval` — and `dsimp`-evaluating the words first makes every tactic step traverse megabyte terms). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- The refinement of the hole `u` (the pair of the sink `C*_7`) into its two strands `(A, A*)`. -/
abbrev xcLS1_tail_σ (d : TwoDualizableData A) : Obj (Option B) := (Obj.atom (some A)).tensor (Obj.atom (some d.dual))

/-- The filling 0-cell of the pair read as one strand: `((xcLS1_tail_σ d).fill A).eval`, which is `A ⊗ d.dual` by `rfl`. -/
abbrev xcLS1_tail_H (d : TwoDualizableData A) : B := ((xcLS1_tail_σ d).fill A).eval

/-- A hole-word with the pair refined into two strands: `Word.subst` by `xcLS1_tail_σ d`, then `Word.fill` (the filling is
immaterial, the hole is gone): the words of `xcLS1_chainLHS` at the ten atoms. -/
abbrev xcLS1_tail_S (d : TwoDualizableData A) {s t : Obj (Option B)} (w : Word s t) :
    Word ((s.subst (xcLS1_tail_σ d)).fill A) ((t.subst (xcLS1_tail_σ d)).fill A) :=
  (w.subst (xcLS1_tail_σ d)).fill A

/-- **One factor of the chain, refined and unrefined.** A `rebrConj` factor on the refined stations is HEq to the factor on the
hole-words filled with `xcLS1_tail_H d`, given that the atoms are HEq (they are the same 2-cell: `HEq.rfl`); the bookkeeping
`rebr`s by `rebr_subst`, the context by `tbc_heq_whiskerLeftIso`/`tbc_heq_whiskerRightIso`. The atom's words `ws wt` are explicit:
they cannot be inferred through `Word.subst`/`Word.fill`. -/
theorem xcLS1_tail_factor_heq (d : TwoDualizableData A) {s t m n : Obj (Option B)} (a b : Word s t) (pre : Word s m)
    (post : Word n t) (ws wt : Word m n) {η : (xcLS1_tail_S d ws).eval ≅ (xcLS1_tail_S d wt).eval}
    {η' : (ws.fill (xcLS1_tail_H d)).eval ≅ (wt.fill (xcLS1_tail_H d)).eval} (hη : HEq η η')
    (h₁ : (xcLS1_tail_S d a).braids =
      ((xcLS1_tail_S d pre).comp ((xcLS1_tail_S d ws).comp (xcLS1_tail_S d post))).braids)
    (h₂ : ((xcLS1_tail_S d pre).comp ((xcLS1_tail_S d wt).comp (xcLS1_tail_S d post))).braids =
      (xcLS1_tail_S d b).braids)
    (h₁' : (a.fill (xcLS1_tail_H d)).braids =
      ((pre.fill (xcLS1_tail_H d)).comp ((ws.fill (xcLS1_tail_H d)).comp (post.fill (xcLS1_tail_H d)))).braids)
    (h₂' : ((pre.fill (xcLS1_tail_H d)).comp ((wt.fill (xcLS1_tail_H d)).comp (post.fill (xcLS1_tail_H d)))).braids =
      (b.fill (xcLS1_tail_H d)).braids) :
    HEq (rebrConj (xcLS1_tail_S d a) (xcLS1_tail_S d b) (ctxIso (xcLS1_tail_S d pre) η (xcLS1_tail_S d post)) h₁ h₂)
      (rebrConj (a.fill (xcLS1_tail_H d)) (b.fill (xcLS1_tail_H d))
        (ctxIso (pre.fill (xcLS1_tail_H d)) η' (post.fill (xcLS1_tail_H d))) h₁' h₂') := by
  delta rebrConj
  refine tbc_heq_isoTrans (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _) (tbc_eval_fill_subst _ _ a)
    (tbc_eval_fill_subst _ _ (pre.comp (ws.comp post))) (tbc_eval_fill_subst _ _ b)
    (rebr_subst (xcLS1_tail_σ d) A a (pre.comp (ws.comp post)) h₁ h₁') ?_
  refine tbc_heq_isoTrans (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _)
    (tbc_eval_fill_subst _ _ (pre.comp (ws.comp post))) (tbc_eval_fill_subst _ _ (pre.comp (wt.comp post)))
    (tbc_eval_fill_subst _ _ b) ?_ (rebr_subst (xcLS1_tail_σ d) A (pre.comp (wt.comp post)) b h₂ h₂')
  exact tbc_heq_whiskerLeftIso (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _)
    (tbc_eval_fill_subst _ _ pre) (tbc_eval_fill_subst _ _ (ws.comp post)) (tbc_eval_fill_subst _ _ (wt.comp post))
    (tbc_heq_whiskerRightIso (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _) (Obj.eval_fill_subst _ _ _)
      (tbc_eval_fill_subst _ _ ws) (tbc_eval_fill_subst _ _ wt) (tbc_eval_fill_subst _ _ post) hη)

end TwoDualizableData

end Cattrace
