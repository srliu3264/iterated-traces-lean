import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# Lifting transport identities through a tensor whisker (G3 tools; from G1's XiCoreL_B stage 1)

Any identity `rebrConj … (ctxIso pre η post) = rebrConj … (ctxIso pre' η' post')` holds inside `tlW P` (`rebrConj_lift_tlW`) and
inside `trW _ Q` (`rebrConj_lift_trW`), with the contexts whiskered along, in any outer context. A bare law of the library
(`nu_symm_rebrConj`, `rebrConj_tl_tr_swap`, `rebrConj_tr_tr_assoc`, the hexagon and Yang–Baxter laws, …) is thus whiskered under a
tower `tlW P₁ (tlW P₂ (… (trW _ R)))` by one application per level.

## Usage
* `H` must have the exact shape `rebrConj (pre ⊙ ws ⊙ post) (pre ⊙ wt ⊙ post) (ctxIso pre η post) (id rfl) (id rfl) =
  rebrConj (pre ⊙ ws ⊙ post) (pre ⊙ wt ⊙ post) (ctxIso pre' η' post') hs ht`: a landed law stated as `rebrConj x y … = rebrConj x y …`
  fits by instantiating `x := pre ⊙ ws ⊙ post`, `y := pre ⊙ wt ⊙ post` with `(id rfl)` for its station proofs, and `hs ht` left as `_`.
* Under `rw [rebrConj_lift_tlW P η pre post A D η' pre' post' _ _ H]` the proofs `h₁' h₂'` of the new stations come back as side goals
  (after the main goal; `rotate_left`), closed by `refine h.trans ?_` / `refine Eq.trans ?_ h` with the old station proof `h` and
  `simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]`.
* Nested levels: the inner identity's outer context must have the literal shape `A ⊙ whiskerL P pre` / `whiskerL P post ⊙ D`
  (`A ⊙ whiskerR pre Q` / `whiskerR post Q ⊙ D`); realign with `rebrConj_ctx'` first, with `(pre := …) (post := …)` pinned when the
  same atom occurs twice in the goal — otherwise `rw` rewrites the first occurrence and a delayed `by simp` proves a trivial equation.
  Identity letters `Word.id _` left by the lower levels are dropped by a final `rebrConj_ctx'`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section LiftTl

theorem braids_tl_lift {B : Type u} (P : Obj B) {m n m₀ n₀ : Obj B} (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B}
    (A : Word a (P.tensor m₀)) (D : Word (P.tensor n₀) b) (w : Word m n) :
    ((A.comp (Word.whiskerL P pre)).comp ((Word.whiskerL P w).comp ((Word.whiskerL P post).comp D))).braids =
      (A.comp ((Word.whiskerL P (pre.comp (w.comp post))).comp D)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- `U_P ⊗ (η transported in its context)`, in an outer context, is the atom `U_P ⊗ η` in the whiskered context. -/
theorem rebrConj_tlW_rebrConj_ctx {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (P : Obj B) {m n m₀ n₀ : Obj B}
    {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B} (A : Word a (P.tensor m₀))
    (D : Word (P.tensor n₀) b) {p q : Word m₀ n₀} (k₁ : p.braids = (pre.comp (ws.comp post)).braids)
    (k₂ : (pre.comp (wt.comp post)).braids = q.braids) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P p).comp D)).braids) (h₂ : (A.comp ((Word.whiskerL P q).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P (rebrConj p q (ctxIso pre η post) k₁ k₂)) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P pre)) (tlW P η) ((Word.whiskerL P post).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerL P k₁) D)).trans ((braids_tl_lift P pre post A D ws).symm)))
        ((braids_tl_lift P pre post A D wt).trans ((braids_compL A (braids_compR (braids_whiskerL P k₂) D)).trans h₂)) := by
  rw [rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- **Lifting through `U_P ⊗ _`**: any identity `rebrConj … (ctxIso pre η post) = rebrConj … (ctxIso pre' η' post')` holds inside
`tlW P`, with the contexts whiskered along, in any outer context `A`/`D` (usage: module docstring). -/
theorem rebrConj_lift_tlW {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (P : Obj B) {m n m₀ n₀ : Obj B}
    {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B} (A : Word a (P.tensor m₀))
    (D : Word (P.tensor n₀) b) {m' n' : Obj B} {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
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
  have e₁ := rebrConj_tlW_rebrConj_ctx P η pre post A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) (id rfl) (id rfl)
    (x := x) (y := y) (h₁.trans (braids_tl_lift P pre post A D ws)) ((braids_tl_lift P pre post A D wt).symm.trans h₂)
  have e₂ := rebrConj_tlW_rebrConj_ctx P η' pre' post' A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) hs ht
    (x := x) (y := y) (h₁.trans (braids_tl_lift P pre post A D ws)) ((braids_tl_lift P pre post A D wt).symm.trans h₂)
  rw [H] at e₁
  exact e₁.symm.trans e₂

end LiftTl

section LiftTr

theorem braids_tr_lift {B : Type u} (Q : Obj B) {m n m₀ n₀ : Obj B} (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B}
    (A : Word a (m₀.tensor Q)) (D : Word (n₀.tensor Q) b) (w : Word m n) :
    ((A.comp (Word.whiskerR pre Q)).comp ((Word.whiskerR w Q).comp ((Word.whiskerR post Q).comp D))).braids =
      (A.comp ((Word.whiskerR (pre.comp (w.comp post)) Q).comp D)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- `(η transported in its context) ⊗ U_Q`, in an outer context, is the atom `η ⊗ U_Q` in the whiskered context. -/
theorem rebrConj_trW_rebrConj_ctx {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (Q : Obj B) {m n m₀ n₀ : Obj B}
    {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B} (A : Word a (m₀.tensor Q))
    (D : Word (n₀.tensor Q) b) {p q : Word m₀ n₀} (k₁ : p.braids = (pre.comp (ws.comp post)).braids)
    (k₂ : (pre.comp (wt.comp post)).braids = q.braids) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerR p Q).comp D)).braids) (h₂ : (A.comp ((Word.whiskerR q Q).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerR pre Q)) (trW η Q) ((Word.whiskerR post Q).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerR k₁ Q) D)).trans ((braids_tr_lift Q pre post A D ws).symm)))
        ((braids_tr_lift Q pre post A D wt).trans ((braids_compL A (braids_compR (braids_whiskerR k₂ Q) D)).trans h₂)) := by
  rw [rebrConj_trW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- **Lifting through `_ ⊗ U_Q`**: any identity `rebrConj … (ctxIso pre η post) = rebrConj … (ctxIso pre' η' post')` holds inside
`trW _ Q`, with the contexts whiskered along, in any outer context `A`/`D` (usage: module docstring). -/
theorem rebrConj_lift_trW {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (Q : Obj B) {m n m₀ n₀ : Obj B}
    {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B} (A : Word a (m₀.tensor Q))
    (D : Word (n₀.tensor Q) b) {m' n' : Obj B} {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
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
  have e₁ := rebrConj_trW_rebrConj_ctx Q η pre post A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) (id rfl) (id rfl)
    (x := x) (y := y) (h₁.trans (braids_tr_lift Q pre post A D ws)) ((braids_tr_lift Q pre post A D wt).symm.trans h₂)
  have e₂ := rebrConj_trW_rebrConj_ctx Q η' pre' post' A D (p := pre.comp (ws.comp post)) (q := pre.comp (wt.comp post)) hs ht
    (x := x) (y := y) (h₁.trans (braids_tr_lift Q pre post A D ws)) ((braids_tr_lift Q pre post A D wt).symm.trans h₂)
  rw [H] at e₁
  exact e₁.symm.trans e₂

end LiftTr

end TwoDualizableData
end Cattrace
