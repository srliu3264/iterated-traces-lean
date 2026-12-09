import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TransportBraidCell

/-! # `XiCoreL_ReorderFrame_A3_1_H1`: the hole/refinement passage as heterogeneous equalities (layer A, for `xL_rf_A3_1`)

G2 worker aed0 for ad64's layer A (`xL_rf_A3_1`, the recipe-fixing instance), 2026-10-27. A hole word `w : Word s t` over `Option B` is
evaluated in two forms with the bundle `σ : Obj (Option B)`: the Zb-form `w.fill Zb`, `Zb = (σ.fill X).eval`, with the bundle as ONE strand,
and the refined form `(w.subst σ).fill X` with the bundle as the tensor of its strands. The two evals are heterogeneously equal
(G3's `tbc_eval_fill_subst`, TransportBraidCell), the two bookkeeping cells are (`rebr_subst`, Words.lean, the accepted sorry source of
the frame), hence so is every `rebrConj` factor built from them (`xL_rfA3_1_rebrConj_fill_subst_heq`), with the interchange atom
carried along (`xL_rfA3_1_heq_icW'_fill_subst`, by the `HEq` congruence of `blockInterchange`). `xL_rfA3_1_eq_conj_eqToIso_of_heq`
turns a `HEq` of isos between equal objects into the equation with the two `eqToIso` casts, the shape of the refinement statements;
`xL_rfA3_1_heq_whisker` whiskers a `HEq` of cells by fixed 1-cells. The `HEq` congruences of the structure are TransportBraidCell's
`tbc_heq_*`. Generic in the words; no `sorry` of its own. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section HEqCongr

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cell whiskered by fixed 1-cells, under a `HEq` of the cell between 1-cells equal in the same hom-category. -/
theorem xL_rfA3_1_heq_whisker {a b c e : B} (f : a ⟶ b) (g : c ⟶ e) {X Y X' Y' : b ⟶ c} (hX : X = X') (hY : Y = Y')
    {α : X ≅ Y} {α' : X' ≅ Y'} (h : HEq α α') :
    HEq (whiskerLeftIso f (whiskerRightIso α g)) (whiskerLeftIso f (whiskerRightIso α' g)) := by
  subst hX hY; rw [eq_of_heq h]

/-- A `HEq` of isos between equal objects is the equation with the two casts (the shape of the refinement statements). -/
theorem xL_rfA3_1_eq_conj_eqToIso_of_heq {a b : B} {X Y X' Y' : a ⟶ b} (e₁ : X' = X) (e₂ : Y' = Y) {α : X ≅ Y} {β : X' ≅ Y'}
    (h : HEq α β) : α = (eqToIso e₁).symm ≪≫ (β ≪≫ eqToIso e₂) := by
  subst e₁ e₂; rw [eq_of_heq h]; ext; simp

end HEqCongr

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

theorem xL_rfA3_1_heq_blockInterchange {X X' Y Y' X₁ X₁' Y₁ Y₁' : B} (hX : X = X₁) (hX' : X' = X₁') (hY : Y = Y₁) (hY' : Y' = Y₁')
    {f : X ⟶ X'} {f₁ : X₁ ⟶ X₁'} {g : Y ⟶ Y'} {g₁ : Y₁ ⟶ Y₁'} (hf : HEq f f₁) (hg : HEq g g₁) :
    HEq (blockInterchange f g) (blockInterchange f₁ g₁) := by
  subst hX hX' hY hY'; rw [eq_of_heq hf, eq_of_heq hg]

/-- The interchange atom `icW'` of two hole words, Zb-form vs refined form. -/
theorem xL_rfA3_1_heq_icW'_fill_subst (σ : Obj (Option B)) (X : B) {a a' b b' : Obj (Option B)} (u : Word a a') (v : Word b b') :
    HEq (icW' (u.fill (σ.fill X).eval) (v.fill (σ.fill X).eval)) (icW' ((u.subst σ).fill X) ((v.subst σ).fill X)) :=
  xL_rfA3_1_heq_blockInterchange (Obj.eval_fill_subst σ X a).symm (Obj.eval_fill_subst σ X a').symm
    (Obj.eval_fill_subst σ X b).symm (Obj.eval_fill_subst σ X b').symm
    (tbc_eval_fill_subst σ X u).symm (tbc_eval_fill_subst σ X v).symm

/-- The inverse interchange atom, Zb-form vs refined form. -/
theorem xL_rfA3_1_heq_icW'_symm_fill_subst (σ : Obj (Option B)) (X : B) {a a' b b' : Obj (Option B)} (u : Word a a')
    (v : Word b b') :
    HEq (icW' (u.fill (σ.fill X).eval) (v.fill (σ.fill X).eval)).symm (icW' ((u.subst σ).fill X) ((v.subst σ).fill X)).symm :=
  tbc_heq_isoSymm (Obj.eval_fill_subst σ X (a.tensor b)).symm (Obj.eval_fill_subst σ X (a'.tensor b')).symm
    (tbc_eval_fill_subst σ X (icSrc u v)).symm (tbc_eval_fill_subst σ X (icTgt u v)).symm
    (xL_rfA3_1_heq_icW'_fill_subst σ X u v)

/-- **A `rebrConj` factor on Zb-form words is heterogeneously equal to the factor on the refined words** (stations, context and
atom refined together): the two bookkeeping `rebr`s by `rebr_subst`, the context by the eval `HEq`s, the atom by `hθ`. -/
theorem xL_rfA3_1_rebrConj_fill_subst_heq (σ : Obj (Option B)) (X : B) {s t m n : Obj (Option B)} (W W' : Word s t) (p : Word s m)
    (q : Word n t) {ws wt : Word m n} {θ : (ws.fill (σ.fill X).eval).eval ≅ (wt.fill (σ.fill X).eval).eval}
    {θ' : ((ws.subst σ).fill X).eval ≅ ((wt.subst σ).fill X).eval} (hθ : HEq θ θ')
    (h₁ : (W.fill (σ.fill X).eval).braids =
      ((p.fill (σ.fill X).eval).comp ((ws.fill (σ.fill X).eval).comp (q.fill (σ.fill X).eval))).braids)
    (h₂ : ((p.fill (σ.fill X).eval).comp ((wt.fill (σ.fill X).eval).comp (q.fill (σ.fill X).eval))).braids =
      (W'.fill (σ.fill X).eval).braids)
    (h₁' : ((W.subst σ).fill X).braids = (((p.subst σ).fill X).comp (((ws.subst σ).fill X).comp ((q.subst σ).fill X))).braids)
    (h₂' : (((p.subst σ).fill X).comp (((wt.subst σ).fill X).comp ((q.subst σ).fill X))).braids = ((W'.subst σ).fill X).braids) :
    HEq (rebrConj (W.fill (σ.fill X).eval) (W'.fill (σ.fill X).eval)
          (ctxIso (p.fill (σ.fill X).eval) θ (q.fill (σ.fill X).eval)) h₁ h₂)
        (rebrConj ((W.subst σ).fill X) ((W'.subst σ).fill X) (ctxIso ((p.subst σ).fill X) θ' ((q.subst σ).fill X)) h₁' h₂') := by
  unfold rebrConj
  refine tbc_heq_isoTrans (Obj.eval_fill_subst σ X s).symm (Obj.eval_fill_subst σ X t).symm
    (tbc_eval_fill_subst σ X W).symm (tbc_eval_fill_subst σ X (p.comp (ws.comp q))).symm
    (tbc_eval_fill_subst σ X W').symm (rebr_subst σ X W (p.comp (ws.comp q)) h₁' h₁).symm ?_
  refine tbc_heq_isoTrans (Obj.eval_fill_subst σ X s).symm (Obj.eval_fill_subst σ X t).symm
    (tbc_eval_fill_subst σ X (p.comp (ws.comp q))).symm (tbc_eval_fill_subst σ X (p.comp (wt.comp q))).symm
    (tbc_eval_fill_subst σ X W').symm ?_ (rebr_subst σ X (p.comp (wt.comp q)) W' h₂' h₂).symm
  exact tbc_heq_whiskerLeftIso (Obj.eval_fill_subst σ X s).symm (Obj.eval_fill_subst σ X m).symm
    (Obj.eval_fill_subst σ X t).symm (tbc_eval_fill_subst σ X p).symm
    (tbc_eval_fill_subst σ X (ws.comp q)).symm (tbc_eval_fill_subst σ X (wt.comp q)).symm
    (tbc_heq_whiskerRightIso (Obj.eval_fill_subst σ X m).symm (Obj.eval_fill_subst σ X n).symm
      (Obj.eval_fill_subst σ X t).symm (tbc_eval_fill_subst σ X ws).symm
      (tbc_eval_fill_subst σ X wt).symm (tbc_eval_fill_subst σ X q).symm hθ)

end Monoidal

end TwoDualizableData

end Cattrace
