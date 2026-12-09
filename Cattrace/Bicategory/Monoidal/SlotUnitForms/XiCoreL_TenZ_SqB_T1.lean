import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter

/-! # `XiCoreL_TenZ_SqB_T1`: chains of atoms under a whisker tower — peel and fold

G4 hand for `XiCoreL_TenZ_SqB`, 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqB_T1`; no `sorry`.
Generic tools for lifting a law between chains of `rebrConj` atoms (`shuffle22_pair`, `syllepsis_tensor_rebrConj`) through the strand
whiskers of a wider word, where every atom of the law appears as `tlW P (trW η Q)` or `tlW P₁ (tlW P₂ (trW η Q))`:

* **peel** (`xL_tenZ_B_peel_tl_tr`, `xL_tenZ_B_peel_tl_tl_tr`): the nested atom `tlW P (trW (rebrConj p q (ctxIso pre η post)) Q)` in an
  outer context `(A, D)` is the atom `tlW P (trW η Q)` in the whiskered context `(A ⊙ P ◁ (pre ▷ Q), P ◁ (post ▷ Q) ⊙ D)`
  (`rebrConj_tlW_rebrConj_ctx` of XiLiftTools, one level deeper);
* **fold** (`xL_tenZ_B_fold₂/₃/₄`): a chain of atoms `ctxIso A (F cᵢ) D` for a functorial tower `F` is the single atom
  `ctxIso A (F (c₁ ≪≫ … ≪≫ cₙ)) D`, the intermediate stations being immaterial.

A law `c₁ ≪≫ c₂ ≪≫ c₃ = d₁ ≪≫ … ≪≫ d₄` between inner chains is then lifted by: peel backwards on every atom, fold both sides, rewrite with
the law, unfold, peel forwards (XiCoreL_TenZ_SqB_T2, _T3). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Peel

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
/-- Braids: the nested station word is the peeled station word (one `tlW`, one `trW`). -/
theorem xL_tenZ_B_br_tl_tr (P Q : Obj B) {m n m₀ n₀ : Obj B} (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B}
    (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b) (w : Word m n) :
    (A.comp ((Word.whiskerL P (Word.whiskerR (pre.comp (w.comp post)) Q)).comp D)).braids =
      ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
        ((Word.whiskerL P (Word.whiskerR w Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- **Peel, one `tlW` and one `trW`**: `U_P ⊗ ((η transported in its context) ⊗ U_Q)` in an outer context is the atom
`U_P ⊗ (η ⊗ U_Q)` in the whiskered context. -/
theorem xL_tenZ_B_peel_tl_tr (P Q : Obj B) {m n m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {a b : Obj B} (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b) {p q : Word m₀ n₀}
    (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P (Word.whiskerR p Q)).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q))
          ((Word.whiskerL P (Word.whiskerR post Q)).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR k₁ Q)) D)).trans
          (xL_tenZ_B_br_tl_tr P Q pre post A D ws)))
        ((xL_tenZ_B_br_tl_tr P Q pre post A D wt).symm.trans
          ((braids_compL A (braids_compR (braids_whiskerL P (braids_whiskerR k₂ Q)) D)).trans h₂)) := by
  rw [rebrConj_trW, rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, rebrConj_tlW, tlW_ctx_eq, rebrConj_conj,
    ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- `xL_tenZ_B_peel_tl_tr` with the station proofs of both sides as hypotheses (for `rw` without side goals). -/
theorem xL_tenZ_B_peel_tl_tr' (P Q : Obj B) {m n m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {a b : Obj B} (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b) {p q : Word m₀ n₀}
    (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids) {x y : Word a b}
    (h₁ : x.braids = (A.comp ((Word.whiskerL P (Word.whiskerR p Q)).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
      ((Word.whiskerL P (Word.whiskerR ws Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids)
    (h₂' : ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
      ((Word.whiskerL P (Word.whiskerR wt Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q))
          ((Word.whiskerL P (Word.whiskerR post Q)).comp D)) h₁' h₂' := by
  rw [xL_tenZ_B_peel_tl_tr]

omit [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] in
/-- Braids: the nested station word is the peeled station word (two `tlW`s, one `trW`). -/
theorem xL_tenZ_B_br_tl_tl_tr (P₁ P₂ Q : Obj B) {m n m₀ n₀ : Obj B} (pre : Word m₀ m) (post : Word n n₀) {a b : Obj B}
    (A : Word a (P₁.tensor (P₂.tensor (m₀.tensor Q)))) (D : Word (P₁.tensor (P₂.tensor (n₀.tensor Q))) b) (w : Word m n) :
    (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR (pre.comp (w.comp post)) Q))).comp D)).braids =
      ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR pre Q)))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR w Q))).comp
          ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR post Q))).comp D))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- **Peel, two `tlW`s and one `trW`**. -/
theorem xL_tenZ_B_peel_tl_tl_tr (P₁ P₂ Q : Obj B) {m n m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {a b : Obj B} (A : Word a (P₁.tensor (P₂.tensor (m₀.tensor Q)))) (D : Word (P₁.tensor (P₂.tensor (n₀.tensor Q))) b)
    {p q : Word m₀ n₀} (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR p Q))).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR q Q))).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q))) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR pre Q)))) (tlW P₁ (tlW P₂ (trW η Q)))
          ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR post Q))).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerL P₁ (braids_whiskerL P₂ (braids_whiskerR k₁ Q))) D)).trans
          (xL_tenZ_B_br_tl_tl_tr P₁ P₂ Q pre post A D ws)))
        ((xL_tenZ_B_br_tl_tl_tr P₁ P₂ Q pre post A D wt).symm.trans
          ((braids_compL A (braids_compR (braids_whiskerL P₁ (braids_whiskerL P₂ (braids_whiskerR k₂ Q))) D)).trans h₂)) := by
  rw [rebrConj_trW, rebrConj_tlW, rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, rebrConj_tlW, tlW_ctx_eq, rebrConj_tlW,
    rebrConj_tlW, tlW_ctx_eq]
  simp only [rebrConj_conj]
  rw [ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

/-- `xL_tenZ_B_peel_tl_tl_tr` with the station proofs of both sides as hypotheses. -/
theorem xL_tenZ_B_peel_tl_tl_tr' (P₁ P₂ Q : Obj B) {m n m₀ n₀ : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {a b : Obj B} (A : Word a (P₁.tensor (P₂.tensor (m₀.tensor Q)))) (D : Word (P₁.tensor (P₂.tensor (n₀.tensor Q))) b)
    {p q : Word m₀ n₀} (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR p Q))).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR q Q))).comp D)).braids = y.braids)
    (h₁' : x.braids = ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR pre Q)))).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR ws Q))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR post Q))).comp D))).braids)
    (h₂' : ((A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR pre Q)))).comp
      ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR wt Q))).comp
        ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR post Q))).comp D))).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P₁ (tlW P₂ (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q))) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR pre Q)))) (tlW P₁ (tlW P₂ (trW η Q)))
          ((Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerR post Q))).comp D)) h₁' h₂' := by
  rw [xL_tenZ_B_peel_tl_tl_tr]

end Peel

section Fold

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {m₀ n₀ M N : Obj B} (G : Word m₀ n₀ → Word M N)
  (F : ∀ {w₁ w₂ : Word m₀ n₀}, (w₁.eval ≅ w₂.eval) → ((G w₁).eval ≅ (G w₂).eval))
  (hF : ∀ {w₁ w₂ w₃ : Word m₀ n₀} (α : w₁.eval ≅ w₂.eval) (β : w₂.eval ≅ w₃.eval), F (α ≪≫ β) = F α ≪≫ F β)
  {a b : Obj B} (A : Word a M) (D : Word N b)
include hF

/-- **Fold, two atoms**: two atoms under a functorial tower `F`, in one outer context, are the tower of their composite. -/
theorem xL_tenZ_B_fold₂ {w₁ w₂ w₃ : Word m₀ n₀} (c₁ : w₁.eval ≅ w₂.eval) (c₂ : w₂.eval ≅ w₃.eval) {x m₁ y : Word a b}
    (h₁ : x.braids = (A.comp ((G w₁).comp D)).braids) (k₁ : (A.comp ((G w₂).comp D)).braids = m₁.braids)
    (k₁' : m₁.braids = (A.comp ((G w₂).comp D)).braids) (h₂ : (A.comp ((G w₃).comp D)).braids = y.braids) :
    rebrConj x m₁ (ctxIso A (F c₁) D) h₁ k₁ ≪≫ rebrConj m₁ y (ctxIso A (F c₂) D) k₁' h₂ =
      rebrConj x y (ctxIso A (F (c₁ ≪≫ c₂)) D) h₁ h₂ := by
  rw [hF, ctxIso_trans]
  ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]

/-- **Fold, three atoms.** -/
theorem xL_tenZ_B_fold₃ {w₁ w₂ w₃ w₄ : Word m₀ n₀} (c₁ : w₁.eval ≅ w₂.eval) (c₂ : w₂.eval ≅ w₃.eval) (c₃ : w₃.eval ≅ w₄.eval)
    {x m₁ m₂ y : Word a b}
    (h₁ : x.braids = (A.comp ((G w₁).comp D)).braids) (k₁ : (A.comp ((G w₂).comp D)).braids = m₁.braids)
    (k₁' : m₁.braids = (A.comp ((G w₂).comp D)).braids) (k₂ : (A.comp ((G w₃).comp D)).braids = m₂.braids)
    (k₂' : m₂.braids = (A.comp ((G w₃).comp D)).braids) (h₂ : (A.comp ((G w₄).comp D)).braids = y.braids) :
    rebrConj x m₁ (ctxIso A (F c₁) D) h₁ k₁ ≪≫ rebrConj m₁ m₂ (ctxIso A (F c₂) D) k₁' k₂ ≪≫
        rebrConj m₂ y (ctxIso A (F c₃) D) k₂' h₂ =
      rebrConj x y (ctxIso A (F (c₁ ≪≫ c₂ ≪≫ c₃)) D) h₁ h₂ := by
  rw [hF, hF, ctxIso_trans, ctxIso_trans]
  ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]

/-- **Fold, four atoms.** -/
theorem xL_tenZ_B_fold₄ {w₁ w₂ w₃ w₄ w₅ : Word m₀ n₀} (c₁ : w₁.eval ≅ w₂.eval) (c₂ : w₂.eval ≅ w₃.eval) (c₃ : w₃.eval ≅ w₄.eval)
    (c₄ : w₄.eval ≅ w₅.eval) {x m₁ m₂ m₃ y : Word a b}
    (h₁ : x.braids = (A.comp ((G w₁).comp D)).braids) (k₁ : (A.comp ((G w₂).comp D)).braids = m₁.braids)
    (k₁' : m₁.braids = (A.comp ((G w₂).comp D)).braids) (k₂ : (A.comp ((G w₃).comp D)).braids = m₂.braids)
    (k₂' : m₂.braids = (A.comp ((G w₃).comp D)).braids) (k₃ : (A.comp ((G w₄).comp D)).braids = m₃.braids)
    (k₃' : m₃.braids = (A.comp ((G w₄).comp D)).braids) (h₂ : (A.comp ((G w₅).comp D)).braids = y.braids) :
    rebrConj x m₁ (ctxIso A (F c₁) D) h₁ k₁ ≪≫ rebrConj m₁ m₂ (ctxIso A (F c₂) D) k₁' k₂ ≪≫
        rebrConj m₂ m₃ (ctxIso A (F c₃) D) k₂' k₃ ≪≫ rebrConj m₃ y (ctxIso A (F c₄) D) k₃' h₂ =
      rebrConj x y (ctxIso A (F (c₁ ≪≫ c₂ ≪≫ c₃ ≪≫ c₄)) D) h₁ h₂ := by
  rw [hF, hF, hF, ctxIso_trans, ctxIso_trans, ctxIso_trans]
  ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]

end Fold

section Towers

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The tower `U_P ⊗ (− ⊗ U_Q)` is functorial. -/
theorem xL_tenZ_B_tl_tr_trans (P Q : Obj B) {m n : Obj B} {w₁ w₂ w₃ : Word m n} (α : w₁.eval ≅ w₂.eval) (β : w₂.eval ≅ w₃.eval) :
    tlW P (trW (α ≪≫ β) Q) = tlW P (trW α Q) ≪≫ tlW P (trW β Q) := by
  rw [trW_trans, tlW_trans]

/-- The tower `U_{P₁} ⊗ (U_{P₂} ⊗ (− ⊗ U_Q))` is functorial. -/
theorem xL_tenZ_B_tl_tl_tr_trans (P₁ P₂ Q : Obj B) {m n : Obj B} {w₁ w₂ w₃ : Word m n} (α : w₁.eval ≅ w₂.eval) (β : w₂.eval ≅ w₃.eval) :
    tlW P₁ (tlW P₂ (trW (α ≪≫ β) Q)) = tlW P₁ (tlW P₂ (trW α Q)) ≪≫ tlW P₁ (tlW P₂ (trW β Q)) := by
  rw [trW_trans, tlW_trans, tlW_trans]

end Towers

end TwoDualizableData

end Cattrace
