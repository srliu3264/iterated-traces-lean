import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# XiCoreL_B, stage 1: `rebrConj` identities lifted through a whiskering (G1 worker D for G3's af404)

A transport identity between two atoms in context, `ctxIso pre η post = ctxIso pre' η' post'` as `rebrConj`s, holds after
`U_P ⊗ _` (`xcLB_lift_tlW`) and after `_ ⊗ U_Q` (`xcLB_lift_trW`), the contexts whiskered along. Used to apply the stacked-whisker
rules (C7), (C8) of `MergeAssocStacked` and the symmetry `nu_symm_rebrConj` inside `tlW P₁ (tlW P₂ (trW _ R))`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

section LiftTl
variable (P : Obj B) {m n m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m) (post : Word n n₀)
  {a b : Obj B} (A : Word a (P.tensor m₀)) (D : Word (P.tensor n₀) b)

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xcLB_braids_tl_lift (w : Word m n) :
    ((A.comp (Word.whiskerL P pre)).comp ((Word.whiskerL P w).comp ((Word.whiskerL P post).comp D))).braids =
      (A.comp ((Word.whiskerL P (pre.comp (w.comp post))).comp D)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- `U_P ⊗ (η transported in its context)`, in an outer context, is the atom `U_P ⊗ η` in the whiskered context. -/
theorem xcLB_tlW_rebrConj_ctx {p q : Word m₀ n₀} (k₁ : p.braids = (pre.comp (ws.comp post)).braids)
    (k₂ : (pre.comp (wt.comp post)).braids = q.braids) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P p).comp D)).braids) (h₂ : (A.comp ((Word.whiskerL P q).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P (rebrConj p q (ctxIso pre η post) k₁ k₂)) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P pre)) (tlW P η) ((Word.whiskerL P post).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerL P k₁) D)).trans
          ((xcLB_braids_tl_lift P pre post A D ws).symm)))
        ((xcLB_braids_tl_lift P pre post A D wt).trans ((braids_compL A (braids_compR (braids_whiskerL P k₂) D)).trans h₂)) := by
  rw [rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- **Lifting through `U_P ⊗ _`**: a transport identity between two atoms in context holds inside `tlW P`, in any outer context. -/
theorem xcLB_lift_tlW {m' n' : Obj B} {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht)
    {x y : Word a b} (h₁ : x.braids = ((A.comp (Word.whiskerL P pre)).comp ((Word.whiskerL P ws).comp ((Word.whiskerL P post).comp D))).braids)
    (h₂ : ((A.comp (Word.whiskerL P pre)).comp ((Word.whiskerL P wt).comp ((Word.whiskerL P post).comp D))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P pre')).comp ((Word.whiskerL P ws').comp ((Word.whiskerL P post').comp D))).braids)
    (h₂' : ((A.comp (Word.whiskerL P pre')).comp ((Word.whiskerL P wt').comp ((Word.whiskerL P post').comp D))).braids = y.braids) :
    rebrConj x y (ctxIso (A.comp (Word.whiskerL P pre)) (tlW P η) ((Word.whiskerL P post).comp D)) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P pre')) (tlW P η') ((Word.whiskerL P post').comp D)) h₁' h₂' := by
  have e₁ := xcLB_tlW_rebrConj_ctx P η pre post A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) (id rfl) (id rfl)
    (x := x) (y := y) (h₁.trans (xcLB_braids_tl_lift P pre post A D ws)) ((xcLB_braids_tl_lift P pre post A D wt).symm.trans h₂)
  have e₂ := xcLB_tlW_rebrConj_ctx P η' pre' post' A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) hs ht
    (x := x) (y := y) (h₁.trans (xcLB_braids_tl_lift P pre post A D ws)) ((xcLB_braids_tl_lift P pre post A D wt).symm.trans h₂)
  rw [H] at e₁
  exact e₁.symm.trans e₂

end LiftTl

section LiftTr
variable (Q : Obj B) {m n m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m) (post : Word n n₀)
  {a b : Obj B} (A : Word a (m₀.tensor Q)) (D : Word (n₀.tensor Q) b)

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
theorem xcLB_braids_tr_lift (w : Word m n) :
    ((A.comp (Word.whiskerR pre Q)).comp ((Word.whiskerR w Q).comp ((Word.whiskerR post Q).comp D))).braids =
      (A.comp ((Word.whiskerR (pre.comp (w.comp post)) Q).comp D)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- `(η transported in its context) ⊗ U_Q`, in an outer context, is the atom `η ⊗ U_Q` in the whiskered context. -/
theorem xcLB_trW_rebrConj_ctx {p q : Word m₀ n₀} (k₁ : p.braids = (pre.comp (ws.comp post)).braids)
    (k₂ : (pre.comp (wt.comp post)).braids = q.braids) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerR p Q).comp D)).braids) (h₂ : (A.comp ((Word.whiskerR q Q).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerR pre Q)) (trW η Q) ((Word.whiskerR post Q).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerR k₁ Q) D)).trans
          ((xcLB_braids_tr_lift Q pre post A D ws).symm)))
        ((xcLB_braids_tr_lift Q pre post A D wt).trans ((braids_compL A (braids_compR (braids_whiskerR k₂ Q) D)).trans h₂)) := by
  rw [rebrConj_trW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- **Lifting through `_ ⊗ U_Q`**: a transport identity between two atoms in context holds inside `trW _ Q`, in any outer context. -/
theorem xcLB_lift_trW {m' n' : Obj B} {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht)
    {x y : Word a b} (h₁ : x.braids = ((A.comp (Word.whiskerR pre Q)).comp ((Word.whiskerR ws Q).comp ((Word.whiskerR post Q).comp D))).braids)
    (h₂ : ((A.comp (Word.whiskerR pre Q)).comp ((Word.whiskerR wt Q).comp ((Word.whiskerR post Q).comp D))).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerR pre' Q)).comp ((Word.whiskerR ws' Q).comp ((Word.whiskerR post' Q).comp D))).braids)
    (h₂' : ((A.comp (Word.whiskerR pre' Q)).comp ((Word.whiskerR wt' Q).comp ((Word.whiskerR post' Q).comp D))).braids = y.braids) :
    rebrConj x y (ctxIso (A.comp (Word.whiskerR pre Q)) (trW η Q) ((Word.whiskerR post Q).comp D)) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerR pre' Q)) (trW η' Q) ((Word.whiskerR post' Q).comp D)) h₁' h₂' := by
  have e₁ := xcLB_trW_rebrConj_ctx Q η pre post A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) (id rfl) (id rfl)
    (x := x) (y := y) (h₁.trans (xcLB_braids_tr_lift Q pre post A D ws)) ((xcLB_braids_tr_lift Q pre post A D wt).symm.trans h₂)
  have e₂ := xcLB_trW_rebrConj_ctx Q η' pre' post' A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) hs ht
    (x := x) (y := y) (h₁.trans (xcLB_braids_tr_lift Q pre post A D ws)) ((xcLB_braids_tr_lift Q pre post A D wt).symm.trans h₂)
  rw [H] at e₁
  exact e₁.symm.trans e₂

end LiftTr

end TwoDualizableData
end Cattrace
