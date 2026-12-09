import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqC_T3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools

/-! # `XiCoreL_TenZ_SqC_T5`: the lift kit at the top level and under `trW _ Q`; `icW'` with a whiskered right block

G1 (SqC worker) for `XiCoreL_TenZ_SqC`, 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqC_T5`; no `sorry`.
Companions of T3/T4 for atoms that stand under no left whisker (the shuffle22 site C.3 of the TenZ square of part C, whose atoms are
`trW _ R`): `xL_tenZ_C_lift0_hom` (a `rebrConj` identity applied to an atom with free context), `xL_tenZ_C_liftR_hom` (under `trW _ Q`,
`rebrConj_lift_trW`), `xL_tenZ_C_trW_unfold_hom` (the block cell `trW (rebrConj p q (ctxIso pre η post)) Q` unfolded; the fold is T3's
`xL_tenZ_C_trW_fold_hom`), `xL_tenZ_C_trW_combine_hom` (two block cells compose inside `trW _ Q`), `xL_tenZ_C_icW'_rest_right_iso`
(`icW' u (v ▷ R)` is `trW (icW' u v) R` between the associators; `icW_rest_right` read through `icW_symm`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A `rebrConj` identity of an atom applied in the hom form, the context free. -/
theorem xL_tenZ_C_lift0_hom {a b m n m' n' : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word a m) (post : Word n b)
    {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word a m') (post' : Word n' b)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht)
    (p₁ : Word a m) (q₁ : Word n b) (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = post.braids)
    (e₀ : (p₁.comp (ws.comp q₁)).braids = (pre'.comp (ws'.comp post')).braids)
    (e₂ : (pre'.comp (wt'.comp post')).braids = (p₁.comp (wt.comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp (wt.comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ η q₁).hom ≫ f = (rebr _ _ e₀).hom ≫ (ctxIso pre' η' post').hom ≫ (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ pre η q₁ post hp₁ hq₁, xL_tenZ_atom_hom η pre post η' pre' post' hs ht H]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- A `rebrConj` identity of an atom applied under `trW _ Q`, hom form with free contexts. -/
theorem xL_tenZ_C_liftR_hom {a b m n m₀ n₀ : Obj B} (Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) (A : Word a (m₀.tensor Q)) (D : Word (n₀.tensor Q) b) {m' n' : Obj B} {ws' wt' : Word m' n'}
    (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht)
    (p₁ : Word a (m.tensor Q)) (q₁ : Word (n.tensor Q) b)
    (hp₁ : p₁.braids = (A.comp (Word.whiskerR pre Q)).braids) (hq₁ : q₁.braids = ((Word.whiskerR post Q).comp D).braids)
    (e₀ : (p₁.comp ((Word.whiskerR ws Q).comp q₁)).braids =
      ((A.comp (Word.whiskerR pre' Q)).comp ((Word.whiskerR ws' Q).comp ((Word.whiskerR post' Q).comp D))).braids)
    (e₂ : ((A.comp (Word.whiskerR pre' Q)).comp ((Word.whiskerR wt' Q).comp ((Word.whiskerR post' Q).comp D))).braids =
      (p₁.comp ((Word.whiskerR wt Q).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerR wt Q).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (trW η Q) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso (A.comp (Word.whiskerR pre' Q)) (trW η' Q) ((Word.whiskerR post' Q).comp D)).hom ≫
        (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerR pre Q)) (trW η Q) q₁ ((Word.whiskerR post Q).comp D) hp₁ hq₁,
    xL_tenZ_atom_hom (trW η Q) (A.comp (Word.whiskerR pre Q)) ((Word.whiskerR post Q).comp D) (trW η' Q)
      (A.comp (Word.whiskerR pre' Q)) ((Word.whiskerR post' Q).comp D)
      ((braids_tr_lift Q pre post A D ws).trans ((braids_compL A (braids_compR (braids_whiskerR hs Q) D)).trans
        (braids_tr_lift Q pre' post' A D ws').symm))
      ((braids_tr_lift Q pre' post' A D wt').trans ((braids_compL A (braids_compR (braids_whiskerR ht Q) D)).trans
        (braids_tr_lift Q pre post A D wt).symm))
      (rebrConj_lift_trW Q η pre post A D η' pre' post' hs ht H (id rfl) (id rfl) _ _)]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- `rebrConj_trW_rebrConj_ctx` in the hom form: the block cell `trW (rebrConj p q (ctxIso pre η post)) Q` unfolded. -/
theorem xL_tenZ_C_trW_unfold_hom {a b m n m₀ n₀ : Obj B} (Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) (A : Word a (m₀.tensor Q)) (D : Word (n₀.tensor Q) b) (p q : Word m₀ n₀)
    (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    (e₀ : (A.comp ((Word.whiskerR p Q).comp D)).braids =
      ((A.comp (Word.whiskerR pre Q)).comp ((Word.whiskerR ws Q).comp ((Word.whiskerR post Q).comp D))).braids)
    (e₂ : ((A.comp (Word.whiskerR pre Q)).comp ((Word.whiskerR wt Q).comp ((Word.whiskerR post Q).comp D))).braids =
      (A.comp ((Word.whiskerR q Q).comp D)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (A.comp ((Word.whiskerR q Q).comp D)).eval ⟶ Ω) :
    (ctxIso A (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q) D).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso (A.comp (Word.whiskerR pre Q)) (trW η Q) ((Word.whiskerR post Q).comp D)).hom ≫
        (rebr _ _ e₂).hom ≫ f :=
  xL_tenZ_atom_hom (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q) A D (trW η Q) (A.comp (Word.whiskerR pre Q))
    ((Word.whiskerR post Q).comp D) e₀ e₂ (rebrConj_trW_rebrConj_ctx Q η pre post A D k₁ k₂ (id rfl) (id rfl)) f

/-- Two block cells in one context compose inside `trW _ Q`. -/
theorem xL_tenZ_C_trW_combine_hom {a b m₀ n₀ : Obj B} (Q : Obj B) {p q r : Word m₀ n₀} (ζ₁ : p.eval ≅ q.eval) (ζ₂ : q.eval ≅ r.eval)
    (A : Word a (m₀.tensor Q)) (D : Word (n₀.tensor Q) b)
    (e : (A.comp ((Word.whiskerR q Q).comp D)).braids = (A.comp ((Word.whiskerR q Q).comp D)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (A.comp ((Word.whiskerR r Q).comp D)).eval ⟶ Ω) :
    (ctxIso A (trW ζ₁ Q) D).hom ≫ (rebr _ _ e).hom ≫ (ctxIso A (trW ζ₂ Q) D).hom ≫ f =
      (ctxIso A (trW (ζ₁ ≪≫ ζ₂) Q) D).hom ≫ f := by
  rw [rebr_hom_self, Category.id_comp, trW_trans, ctxIso_trans, Iso.trans_hom, Category.assoc]

/-- `icW' u (v ▷ R)` is `trW (icW' u v) R` between the associators (`icW_rest_right` read through `icW_symm`). -/
theorem xL_tenZ_C_icW'_rest_right_iso {a b s s' t t' : Obj B} (R : Obj B) (pre : Word a (s.tensor (t.tensor R))) (u : Word s s')
    (v : Word t t') (post : Word (s'.tensor (t'.tensor R)) b)
    (h₁ : (icTgt u (Word.whiskerR v R)).braids =
      ((Word.assocInv s t R).comp ((Word.whiskerR (icTgt u v) R).comp (Word.assoc s' t' R))).braids)
    (h₂ : ((Word.assocInv s t R).comp ((Word.whiskerR (icSrc u v) R).comp (Word.assoc s' t' R))).braids =
      (icSrc u (Word.whiskerR v R)).braids)
    {A C : Word a b} (k₁ : A.braids = (pre.comp ((icSrc u (Word.whiskerR v R)).comp post)).braids)
    (k₂ : (pre.comp ((icTgt u (Word.whiskerR v R)).comp post)).braids = C.braids)
    (k₁' : A.braids = ((pre.comp (Word.assocInv s t R)).comp ((Word.whiskerR (icSrc u v) R).comp ((Word.assoc s' t' R).comp post))).braids)
    (k₂' : ((pre.comp (Word.assocInv s t R)).comp ((Word.whiskerR (icTgt u v) R).comp ((Word.assoc s' t' R).comp post))).braids =
      C.braids) :
    rebrConj A C (ctxIso pre (icW' u (Word.whiskerR v R)) post) k₁ k₂ =
      rebrConj A C (ctxIso (pre.comp (Word.assocInv s t R)) (trW (icW' u v) R) ((Word.assoc s' t' R).comp post)) k₁' k₂' := by
  have e' : icW' u (Word.whiskerR v R) = rebrConj (icSrc u (Word.whiskerR v R)) (icTgt u (Word.whiskerR v R))
      (ctxIso (Word.assocInv s t R) (trW (icW' u v) R) (Word.assoc s' t' R)) h₂.symm h₁.symm := by
    rw [← icW_symm, icW_rest_right u v R h₁ h₂, rebrConj_symm, ctxIso_symm, trW_symm, icW_symm]
  rw [e', ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

end TwoDualizableData

end Cattrace
