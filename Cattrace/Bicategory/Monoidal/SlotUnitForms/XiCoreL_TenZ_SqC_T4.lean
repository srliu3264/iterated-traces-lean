import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcLeftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bIC

/-! # `XiCoreL_TenZ_SqC_T4`: the lift kit — a `rebrConj` identity applied under `tlW P` and under `tlW P (trW _ Q)`, block cells at two levels

G1 (SqC worker) for `XiCoreL_TenZ_SqC`, 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqC_T4`; no `sorry`.
The structural laws of the TenZ sites (`hexS3_pair`, `hexSVar₁W_assoc₁`, `rebrConj_tl_tl_assoc`, `rebrConj_tl_tr_swap`, `rebrConj_tr_tr_assoc`)
are stated for bare atoms, while the atoms of γ₁'s chains stand under the strand whiskers `tlW X₁ (trW _ R)`. These lemmas apply a
landed identity `rebrConj (pre ⊙ ws ⊙ post) (pre ⊙ wt ⊙ post) (ctxIso pre η post) (id rfl) (id rfl) = rebrConj … (ctxIso pre' η' post') hs ht`
(the `H` of `rebrConj_lift_tlW`, XiLiftTools) to such an atom in the hom form of `exchange_free` (contexts free, pinned by `braids`):
* `xL_tenZ_C_lift1_hom`: under `tlW P`; `xL_tenZ_C_lift2_hom`: under `tlW P (trW _ Q)` (`xL_tenZ_C_lift_trW_iso` is the `trW` level);
* `xL_tenZ_C_tlW_trW_fold_hom` / `_unfold_hom`: an atom `tlW P (trW η Q)` whose context carries `pre`, `post` inside the whiskers is the
  whiskered block cell `tlW P (trW (rebrConj p q (ctxIso pre η post)) Q)` (`xL_tenZ_C_tlW_trW_fold_iso`), and back;
* `xL_tenZ_C_tlW_trW_combine_hom`: two block cells in one context compose inside the whiskers (`tlW_trans`, `trW_trans`, `ctxIso_trans`) —
  so that a pair law (`hexS3_pair`, `shuffle22_pair`) rewrites the inner composite;
* `xL_tenZ_C_trW_move_iso`: the whisker object of `trW η Q` changed along a braid-free word `mv : Q → Q'` (the interchange `icW ws mv` is
  bookkeeping, `xcK1bIC_icW_braidfree_right`; `icW_natural_left_rebrConj`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A `rebrConj` identity of an atom applied under `tlW P`, hom form with free contexts. -/
theorem xL_tenZ_C_lift1_hom {a b m n m₀ n₀ : Obj B} (P : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) (A : Word a (P.tensor m₀)) (D : Word (P.tensor n₀) b) {m' n' : Obj B} {ws' wt' : Word m' n'}
    (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht)
    (p₁ : Word a (P.tensor m)) (q₁ : Word (P.tensor n) b)
    (hp₁ : p₁.braids = (A.comp (Word.whiskerL P pre)).braids) (hq₁ : q₁.braids = ((Word.whiskerL P post).comp D).braids)
    (e₀ : (p₁.comp ((Word.whiskerL P ws).comp q₁)).braids =
      ((A.comp (Word.whiskerL P pre')).comp ((Word.whiskerL P ws').comp ((Word.whiskerL P post').comp D))).braids)
    (e₂ : ((A.comp (Word.whiskerL P pre')).comp ((Word.whiskerL P wt').comp ((Word.whiskerL P post').comp D))).braids =
      (p₁.comp ((Word.whiskerL P wt).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P wt).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P η) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso (A.comp (Word.whiskerL P pre')) (tlW P η') ((Word.whiskerL P post').comp D)).hom ≫
        (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P pre)) (tlW P η) q₁ ((Word.whiskerL P post).comp D) hp₁ hq₁,
    xL_tenZ_atom_hom (tlW P η) (A.comp (Word.whiskerL P pre)) ((Word.whiskerL P post).comp D) (tlW P η')
      (A.comp (Word.whiskerL P pre')) ((Word.whiskerL P post').comp D)
      ((braids_tl_lift P pre post A D ws).trans ((braids_compL A (braids_compR (braids_whiskerL P hs) D)).trans
        (braids_tl_lift P pre' post' A D ws').symm))
      ((braids_tl_lift P pre' post' A D wt').trans ((braids_compL A (braids_compR (braids_whiskerL P ht) D)).trans
        (braids_tl_lift P pre post A D wt).symm))
      (rebrConj_lift_tlW P η pre post A D η' pre' post' hs ht H (id rfl) (id rfl) _ _)]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- The `trW _ Q` level of the lift: the identity holds for the atoms `trW η Q`, `trW η' Q` with the whiskered contexts. -/
theorem xL_tenZ_C_lift_trW_iso {m n m₀ n₀ : Obj B} (Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) {m' n' : Obj B} {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht) :
    rebrConj ((Word.whiskerR pre Q).comp ((Word.whiskerR ws Q).comp (Word.whiskerR post Q)))
        ((Word.whiskerR pre Q).comp ((Word.whiskerR wt Q).comp (Word.whiskerR post Q)))
        (ctxIso (Word.whiskerR pre Q) (trW η Q) (Word.whiskerR post Q)) (id rfl) (id rfl) =
      rebrConj ((Word.whiskerR pre Q).comp ((Word.whiskerR ws Q).comp (Word.whiskerR post Q)))
        ((Word.whiskerR pre Q).comp ((Word.whiskerR wt Q).comp (Word.whiskerR post Q)))
        (ctxIso (Word.whiskerR pre' Q) (trW η' Q) (Word.whiskerR post' Q))
        ((braids_tr_ctx pre ws post Q).symm.trans ((braids_whiskerR hs Q).trans (braids_tr_ctx pre' ws' post' Q)))
        ((braids_tr_ctx pre' wt' post' Q).symm.trans ((braids_whiskerR ht Q).trans (braids_tr_ctx pre wt post Q))) := by
  have H' : ctxIso pre η post =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht := by
    rw [← H, rebrConj_self]
  rw [← rebrConj_trW_ctx (η := η) (pre := pre) (post := post) (Q := Q) (h₁ := (braids_tr_ctx pre ws post Q).symm)
    (h₂ := braids_tr_ctx pre wt post Q), H', rebrConj_trW, rebrConj_conj, rebrConj_trW_ctx]

/-- A `rebrConj` identity of an atom applied under `tlW P (trW _ Q)`, hom form with free contexts. -/
theorem xL_tenZ_C_lift2_hom {a b m n m₀ n₀ : Obj B} (P Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b) {m' n' : Obj B}
    {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (pre' : Word m₀ m') (post' : Word n' n₀)
    (hs : (pre.comp (ws.comp post)).braids = (pre'.comp (ws'.comp post')).braids)
    (ht : (pre'.comp (wt'.comp post')).braids = (pre.comp (wt.comp post)).braids)
    (H : rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre η post) (id rfl) (id rfl) =
      rebrConj (pre.comp (ws.comp post)) (pre.comp (wt.comp post)) (ctxIso pre' η' post') hs ht)
    (p₁ : Word a (P.tensor (m.tensor Q))) (q₁ : Word (P.tensor (n.tensor Q)) b)
    (hp₁ : p₁.braids = (A.comp (Word.whiskerL P (Word.whiskerR pre Q))).braids)
    (hq₁ : q₁.braids = ((Word.whiskerL P (Word.whiskerR post Q)).comp D).braids)
    (e₀ : (p₁.comp ((Word.whiskerL P (Word.whiskerR ws Q)).comp q₁)).braids =
      ((A.comp (Word.whiskerL P (Word.whiskerR pre' Q))).comp
        ((Word.whiskerL P (Word.whiskerR ws' Q)).comp ((Word.whiskerL P (Word.whiskerR post' Q)).comp D))).braids)
    (e₂ : ((A.comp (Word.whiskerL P (Word.whiskerR pre' Q))).comp
        ((Word.whiskerL P (Word.whiskerR wt' Q)).comp ((Word.whiskerL P (Word.whiskerR post' Q)).comp D))).braids =
      (p₁.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (trW η Q)) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫
        (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre' Q))) (tlW P (trW η' Q))
          ((Word.whiskerL P (Word.whiskerR post' Q)).comp D)).hom ≫ (rebr _ _ e₂).hom ≫ f :=
  xL_tenZ_C_lift1_hom P (trW η Q) (Word.whiskerR pre Q) (Word.whiskerR post Q) A D (trW η' Q) (Word.whiskerR pre' Q)
    (Word.whiskerR post' Q) _ _ (xL_tenZ_C_lift_trW_iso Q η pre post η' pre' post' hs ht H) p₁ q₁ hp₁ hq₁ e₀ e₂ f

/-- An atom `tlW P (trW η Q)` in the context `A ⊙ (P ◁ (pre ▷ Q))`, `(P ◁ (post ▷ Q)) ⊙ D` is the whiskered block cell
`tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)` in the context `A`, `D`. -/
theorem xL_tenZ_C_tlW_trW_fold_iso {a b m n m₀ n₀ : Obj B} (P Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (pre : Word m₀ m) (post : Word n n₀) (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b)
    (p q : Word m₀ n₀) (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    {x y : Word a b} (h₁ : x.braids = (A.comp ((Word.whiskerL P (Word.whiskerR p Q)).comp D)).braids)
    (h₂ : (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids = y.braids) :
    rebrConj x y (ctxIso A (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) D) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q))
          ((Word.whiskerL P (Word.whiskerR post Q)).comp D))
        (h₁.trans ((braids_compL A (braids_compR (braids_whiskerL P ((braids_whiskerR k₁ Q).trans (braids_tr_ctx pre ws post Q))) D)).trans
          (braids_tl_lift P (Word.whiskerR pre Q) (Word.whiskerR post Q) A D (Word.whiskerR ws Q)).symm))
        (((braids_tl_lift P (Word.whiskerR pre Q) (Word.whiskerR post Q) A D (Word.whiskerR wt Q)).trans
          (braids_compL A (braids_compR (braids_whiskerL P ((braids_tr_ctx pre wt post Q).symm.trans (braids_whiskerR k₂ Q))) D))).trans h₂) := by
  rw [rebrConj_trW, trW_ctx_eq, rebrConj_conj, rebrConj_tlW_rebrConj_ctx]

/-- `xL_tenZ_C_tlW_trW_fold_iso` backwards in the hom form: the atom (free context) folded into the block cell. -/
theorem xL_tenZ_C_tlW_trW_fold_hom {a b m n m₀ n₀ : Obj B} (P Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (pre : Word m₀ m) (post : Word n n₀) (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b)
    (p q : Word m₀ n₀) (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    (p₁ : Word a (P.tensor (m.tensor Q))) (q₁ : Word (P.tensor (n.tensor Q)) b)
    (hp₁ : p₁.braids = (A.comp (Word.whiskerL P (Word.whiskerR pre Q))).braids)
    (hq₁ : q₁.braids = ((Word.whiskerL P (Word.whiskerR post Q)).comp D).braids)
    (e₀ : (p₁.comp ((Word.whiskerL P (Word.whiskerR ws Q)).comp q₁)).braids = (A.comp ((Word.whiskerL P (Word.whiskerR p Q)).comp D)).braids)
    (e₂ : (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids = (p₁.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerL P (Word.whiskerR wt Q)).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (tlW P (trW η Q)) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso A (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) D).hom ≫ (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q)) q₁
      ((Word.whiskerL P (Word.whiskerR post Q)).comp D) hp₁ hq₁,
    xL_tenZ_atom_hom (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) A D (tlW P (trW η Q))
      (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) ((Word.whiskerL P (Word.whiskerR post Q)).comp D) _ _
      (xL_tenZ_C_tlW_trW_fold_iso P Q η pre post A D p q k₁ k₂ (id rfl) (id rfl))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- `xL_tenZ_C_tlW_trW_fold_iso` in the hom form: the block cell unfolded into the atom with the whiskered inner context. -/
theorem xL_tenZ_C_tlW_trW_unfold_hom {a b m n m₀ n₀ : Obj B} (P Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval)
    (pre : Word m₀ m) (post : Word n n₀) (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b)
    (p q : Word m₀ n₀) (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    (e₀ : (A.comp ((Word.whiskerL P (Word.whiskerR p Q)).comp D)).braids =
      ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
        ((Word.whiskerL P (Word.whiskerR ws Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids)
    (e₂ : ((A.comp (Word.whiskerL P (Word.whiskerR pre Q))).comp
        ((Word.whiskerL P (Word.whiskerR wt Q)).comp ((Word.whiskerL P (Word.whiskerR post Q)).comp D))).braids =
      (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).eval ⟶ Ω) :
    (ctxIso A (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) D).hom ≫ f =
      (rebr _ _ e₀).hom ≫
        (ctxIso (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) (tlW P (trW η Q))
          ((Word.whiskerL P (Word.whiskerR post Q)).comp D)).hom ≫ (rebr _ _ e₂).hom ≫ f :=
  xL_tenZ_atom_hom (tlW P (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q)) A D (tlW P (trW η Q))
    (A.comp (Word.whiskerL P (Word.whiskerR pre Q))) ((Word.whiskerL P (Word.whiskerR post Q)).comp D) e₀ e₂
    (xL_tenZ_C_tlW_trW_fold_iso P Q η pre post A D p q k₁ k₂ (id rfl) (id rfl)) f

/-- Two whiskered block cells in one context compose inside the whiskers. -/
theorem xL_tenZ_C_tlW_trW_combine_hom {a b m₀ n₀ : Obj B} (P Q : Obj B) {p q r : Word m₀ n₀} (ζ₁ : p.eval ≅ q.eval)
    (ζ₂ : q.eval ≅ r.eval) (A : Word a (P.tensor (m₀.tensor Q))) (D : Word (P.tensor (n₀.tensor Q)) b)
    (e : (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids = (A.comp ((Word.whiskerL P (Word.whiskerR q Q)).comp D)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (A.comp ((Word.whiskerL P (Word.whiskerR r Q)).comp D)).eval ⟶ Ω) :
    (ctxIso A (tlW P (trW ζ₁ Q)) D).hom ≫ (rebr _ _ e).hom ≫ (ctxIso A (tlW P (trW ζ₂ Q)) D).hom ≫ f =
      (ctxIso A (tlW P (trW (ζ₁ ≪≫ ζ₂) Q)) D).hom ≫ f := by
  rw [rebr_hom_self, Category.id_comp, trW_trans, tlW_trans, ctxIso_trans, Iso.trans_hom, Category.assoc]

/-- The whisker object of `trW η Q` moved along a braid-free word `mv : Q → Q'`: `trW η Q` followed by `n ◁ mv` is `m ◁ mv` followed by
`trW η Q'` (the interchange of `ws`, `wt` with `mv` is bookkeeping; `icW_natural_left_rebrConj`). -/
theorem xL_tenZ_C_trW_move_iso {a b m n Q Q' : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (mv : Word Q Q')
    (hmv : mv.braids = []) (hb₁ : (icTgt ws mv).braids = (icSrc ws mv).braids) (hb₂ : (icTgt wt mv).braids = (icSrc wt mv).braids)
    (pre : Word a (m.tensor Q)) (post : Word (n.tensor Q') b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((Word.whiskerR ws Q).comp ((Word.whiskerL n mv).comp post))).braids)
    (h₂ : (pre.comp ((Word.whiskerR wt Q).comp ((Word.whiskerL n mv).comp post))).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerL m mv)).comp ((Word.whiskerR ws Q').comp post)).braids)
    (h₂' : ((pre.comp (Word.whiskerL m mv)).comp ((Word.whiskerR wt Q').comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (trW η Q) ((Word.whiskerL n mv).comp post)) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL m mv)) (trW η Q') post) h₁' h₂' := by
  have N := icW_natural_left_rebrConj pre η mv post (A := A) (M := pre.comp ((icSrc ws mv).comp post))
    (M' := pre.comp ((Word.whiskerR wt Q).comp ((Word.whiskerL n mv).comp post))) (C := C)
    (h₁.trans (braids_nat_src pre mv post ws).symm) rfl (braids_nat_tgt pre mv post ws) h₂' rfl
    (braids_nat_src pre mv post wt).symm
  rw [xcK1bIC_icW_braidfree_right ws mv hmv hb₁, xcK1bIC_icW_braidfree_right wt mv hmv hb₂, ctxIso_rebr, ctxIso_rebr,
    rebrConj_rebr, rebrConj_rebr, rebr_trans_rebrConj, rebrConj_trans_rebr] at N
  exact N.symm

end TwoDualizableData

end Cattrace
