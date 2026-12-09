import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools

/-! # `XiCoreL_TenZ_SqC_T3`: free-context hom forms of landed interchange tools, for the TenZ square of part C

G1 (SqC worker) for `XiCoreL_TenZ_SqC`, 2026-10-30; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_SqC_T3`; no `sorry`.
Each lemma is a landed identity (Tools2, IcBlockShift, XiLiftTools) in the hom form of `exchange_free`: the atoms' contexts in the goal are
free (`_`), pinned to the canonical ones by `braids` hypotheses (`by simp only [Word.braids, …]`), the `rebr` proofs between atoms are
hypotheses unified from the goal.
* `xL_tenZ_C_mergeR_hom`: `xL_tenZ_compR_hom` backwards (`icW' u v₂` with `v₁` before, then `icW' u v₁` with `v₂` after, is `icW' u (v₁ ⊙ v₂)`; M17).
* `xL_tenZ_C_mergeL_hom`: `xL_tenZ_compL_hom` backwards (`icW u₂ v` with `u₁` before, then `icW u₁ v` with `u₂` after, is `icW (u₁ ⊙ u₂) v`; site C.2).
* `xL_tenZ_C_trW_fold_hom`: `rebrConj_trW_rebrConj_ctx` backwards (an atom `trW η Q` whose context carries `pre ▷ Q`, `post ▷ Q` is the
  whiskered block cell `trW (rebrConj p q (ctxIso pre η post)) Q`; site C.2).
* `xL_tenZ_C_icW_shift_hom`, `xL_tenZ_C_icW_unshift_hom`: `xL_tenZ_icW_shift` forwards/backwards (an inert strand `Q` moved between the
  two blocks of an interchange `icW`).
* `xL_tenZ_C_icW_congrL_hom`, `xL_tenZ_C_icW_congrR_hom`: `xL_tenZ_icW_congrL/R` (a block word replaced by a `braids`-equal one). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- Two passes of the left block `u`, first past `v₂` (with `v₁` already before it) then past `v₁` (with `v₂` after), are the one pass
past `v₁ ⊙ v₂`; the contexts of the two atoms are free, pinned by their `braids` to the canonical ones of `xL_tenZ_compR_hom`. -/
theorem xL_tenZ_C_mergeR_hom {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
    (post : Word (s'.tensor t'') b) (p₁ : Word a (s.tensor t')) (q₁ : Word (s'.tensor t'') b) (p₂ : Word a (s.tensor t))
    (q₂ : Word (s'.tensor t') b) (hp₁ : p₁.braids = (pre.comp (Word.whiskerL s v₁)).braids) (hq₁ : q₁.braids = post.braids)
    (hp₂ : p₂.braids = pre.braids) (hq₂ : q₂.braids = ((Word.whiskerL s' v₂).comp post).braids)
    (e₀ : (p₁.comp ((icSrc u v₂).comp q₁)).braids = (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids)
    (e₁ : (p₁.comp ((icTgt u v₂).comp q₁)).braids = (p₂.comp ((icSrc u v₁).comp q₂)).braids)
    (e₂ : (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids = (p₂.comp ((icTgt u v₁).comp q₂)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₂.comp ((icTgt u v₁).comp q₂)).eval ⟶ Ω) :
    (ctxIso p₁ (icW' u v₂) q₁).hom ≫ (rebr _ _ e₁).hom ≫ (ctxIso p₂ (icW' u v₁) q₂).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso pre (icW' u (v₁.comp v₂)) post).hom ≫ (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) q₁ post hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (icW' u v₁) q₂ ((Word.whiskerL s' v₂).comp post) hp₂ hq₂, xL_tenZ_compR_hom]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- Two passes past the right block `v`, first of `u₂` (with `u₁` before it) then of `u₁` (with `u₂` after), are the one pass of
`u₁ ⊙ u₂`; the contexts of the two atoms are free, pinned by their `braids` to the canonical ones of `xL_tenZ_compL_hom`. -/
theorem xL_tenZ_C_mergeL_hom {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
    (post : Word (s''.tensor t') b) (p₁ : Word a (s'.tensor t)) (q₁ : Word (s''.tensor t') b) (p₂ : Word a (s.tensor t))
    (q₂ : Word (s'.tensor t') b) (hp₁ : p₁.braids = (pre.comp (Word.whiskerR u₁ t)).braids) (hq₁ : q₁.braids = post.braids)
    (hp₂ : p₂.braids = pre.braids) (hq₂ : q₂.braids = ((Word.whiskerR u₂ t').comp post).braids)
    (e₀ : (p₁.comp ((icTgt u₂ v).comp q₁)).braids = (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids)
    (e₁ : (p₁.comp ((icSrc u₂ v).comp q₁)).braids = (p₂.comp ((icTgt u₁ v).comp q₂)).braids)
    (e₂ : (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids = (p₂.comp ((icSrc u₁ v).comp q₂)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₂.comp ((icSrc u₁ v).comp q₂)).eval ⟶ Ω) :
    (ctxIso p₁ (icW u₂ v) q₁).hom ≫ (rebr _ _ e₁).hom ≫ (ctxIso p₂ (icW u₁ v) q₂).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso pre (icW (u₁.comp u₂) v) post).hom ≫ (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (pre.comp (Word.whiskerR u₁ t)) (icW u₂ v) q₁ post hp₁ hq₁,
    ctxIso_hom_align_assoc p₂ pre (icW u₁ v) q₂ ((Word.whiskerR u₂ t').comp post) hp₂ hq₂, xL_tenZ_compL_hom]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- An atom `trW η Q` whose context is (up to `braids`) `A ⊙ (pre ▷ Q)`, `(post ▷ Q) ⊙ D` is the whiskered block cell
`trW (rebrConj p q (ctxIso pre η post)) Q` in the context `A`, `D` (`rebrConj_trW_rebrConj_ctx` backwards). -/
theorem xL_tenZ_C_trW_fold_hom {a b m n m₀ n₀ : Obj B} (Q : Obj B) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word m₀ m)
    (post : Word n n₀) (A : Word a (m₀.tensor Q)) (D : Word (n₀.tensor Q) b) (p q : Word m₀ n₀)
    (k₁ : p.braids = (pre.comp (ws.comp post)).braids) (k₂ : (pre.comp (wt.comp post)).braids = q.braids)
    (p₁ : Word a (m.tensor Q)) (q₁ : Word (n.tensor Q) b) (hp₁ : p₁.braids = (A.comp (Word.whiskerR pre Q)).braids)
    (hq₁ : q₁.braids = ((Word.whiskerR post Q).comp D).braids)
    (e₀ : (p₁.comp ((Word.whiskerR ws Q).comp q₁)).braids = (A.comp ((Word.whiskerR p Q).comp D)).braids)
    (e₂ : (A.comp ((Word.whiskerR q Q).comp D)).braids = (p₁.comp ((Word.whiskerR wt Q).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((Word.whiskerR wt Q).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (trW η Q) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso A (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q) D).hom ≫ (rebr _ _ e₂).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (A.comp (Word.whiskerR pre Q)) (trW η Q) q₁ ((Word.whiskerR post Q).comp D) hp₁ hq₁,
    xL_tenZ_atom_hom (trW (rebrConj p q (ctxIso pre η post) k₁ k₂) Q) A D (trW η Q) (A.comp (Word.whiskerR pre Q))
      ((Word.whiskerR post Q).comp D) _ _ (rebrConj_trW_rebrConj_ctx Q η pre post A D k₁ k₂ (id rfl) (id rfl))]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- `xL_tenZ_icW_shift` forwards in the hom form: the inert `Q` of the left block `u ▷ Q` joins the right block. -/
theorem xL_tenZ_C_icW_shift_hom {a b s s' t t' : Obj B} (Q : Obj B) (pre : Word a ((s.tensor Q).tensor t)) (u : Word s s') (v : Word t t')
    (post : Word ((s'.tensor Q).tensor t') b) (p₁ : Word a ((s.tensor Q).tensor t)) (q₁ : Word ((s'.tensor Q).tensor t') b)
    (hp₁ : p₁.braids = pre.braids) (hq₁ : q₁.braids = post.braids)
    (e₁ : (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids)
    (e₂ : ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids)
    (e₀ : (p₁.comp ((icTgt (Word.whiskerR u Q) v).comp q₁)).braids =
      ((pre.comp (Word.assoc s Q t)).comp ((icTgt u (Word.whiskerL Q v)).comp ((Word.assocInv s' Q t').comp post))).braids)
    (e₃ : ((pre.comp (Word.assoc s Q t)).comp ((icSrc u (Word.whiskerL Q v)).comp ((Word.assocInv s' Q t').comp post))).braids =
      (p₁.comp ((icSrc (Word.whiskerR u Q) v).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((icSrc (Word.whiskerR u Q) v).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (icW (Word.whiskerR u Q) v) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso (pre.comp (Word.assoc s Q t)) (icW u (Word.whiskerL Q v)) ((Word.assocInv s' Q t').comp post)).hom ≫
        (rebr _ _ e₃).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ pre (icW (Word.whiskerR u Q) v) q₁ post hp₁ hq₁,
    xL_tenZ_atom_hom (icW (Word.whiskerR u Q) v) pre post (icW u (Word.whiskerL Q v)) (pre.comp (Word.assoc s Q t))
      ((Word.assocInv s' Q t').comp post)
      ((braids_compL pre (braids_compR e₁ post)).trans
        (braids_nest pre (Word.assoc s Q t) (icTgt u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post))
      ((braids_nest pre (Word.assoc s Q t) (icSrc u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post).symm.trans
        (braids_compL pre (braids_compR e₂ post)))
      (xL_tenZ_icW_shift Q pre u v post e₁ e₂ (id rfl) (id rfl) _ _)]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- `xL_tenZ_icW_shift` backwards in the hom form: the inert `Q` of the right block `Q ◁ v` joins the left block. -/
theorem xL_tenZ_C_icW_unshift_hom {a b s s' t t' : Obj B} (Q : Obj B) (pre : Word a ((s.tensor Q).tensor t)) (u : Word s s') (v : Word t t')
    (post : Word ((s'.tensor Q).tensor t') b) (p₁ : Word a (s.tensor (Q.tensor t))) (q₁ : Word (s'.tensor (Q.tensor t')) b)
    (hp₁ : p₁.braids = (pre.comp (Word.assoc s Q t)).braids) (hq₁ : q₁.braids = ((Word.assocInv s' Q t').comp post).braids)
    (e₁ : (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids)
    (e₂ : ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids)
    (e₀ : (p₁.comp ((icTgt u (Word.whiskerL Q v)).comp q₁)).braids = (pre.comp ((icTgt (Word.whiskerR u Q) v).comp post)).braids)
    (e₃ : (pre.comp ((icSrc (Word.whiskerR u Q) v).comp post)).braids = (p₁.comp ((icSrc u (Word.whiskerL Q v)).comp q₁)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (p₁.comp ((icSrc u (Word.whiskerL Q v)).comp q₁)).eval ⟶ Ω) :
    (ctxIso p₁ (icW u (Word.whiskerL Q v)) q₁).hom ≫ f =
      (rebr _ _ e₀).hom ≫ (ctxIso pre (icW (Word.whiskerR u Q) v) post).hom ≫ (rebr _ _ e₃).hom ≫ f := by
  rw [ctxIso_hom_align_assoc p₁ (pre.comp (Word.assoc s Q t)) (icW u (Word.whiskerL Q v)) q₁ ((Word.assocInv s' Q t').comp post) hp₁ hq₁,
    xL_tenZ_atom_hom (icW (Word.whiskerR u Q) v) pre post (icW u (Word.whiskerL Q v)) (pre.comp (Word.assoc s Q t))
      ((Word.assocInv s' Q t').comp post)
      ((braids_compL pre (braids_compR e₁ post)).trans
        (braids_nest pre (Word.assoc s Q t) (icTgt u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post))
      ((braids_nest pre (Word.assoc s Q t) (icSrc u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post).symm.trans
        (braids_compL pre (braids_compR e₂ post)))
      (xL_tenZ_icW_shift Q pre u v post e₁ e₂ (id rfl) (id rfl) _ _)]
  simp only [Category.assoc, rebr_hom_trans_assoc]

/-- `xL_tenZ_icW_congrL` in the hom form: the left block word replaced by a `braids`-equal one, the context unchanged. -/
theorem xL_tenZ_C_icW_congrL_hom {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u u' : Word s s') (v : Word t t')
    (post : Word (s'.tensor t') b) (hu : u.braids = u'.braids)
    (e₀ : (pre.comp ((icTgt u v).comp post)).braids = (pre.comp ((icTgt u' v).comp post)).braids)
    (e₁ : (pre.comp ((icSrc u' v).comp post)).braids = (pre.comp ((icSrc u v).comp post)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (pre.comp ((icSrc u v).comp post)).eval ⟶ Ω) :
    (ctxIso pre (icW u v) post).hom ≫ f = (rebr _ _ e₀).hom ≫ (ctxIso pre (icW u' v) post).hom ≫ (rebr _ _ e₁).hom ≫ f :=
  xL_tenZ_atom_hom (icW u v) pre post (icW u' v) pre post e₀ e₁ (xL_tenZ_icW_congrL pre u u' v post hu (id rfl) (id rfl) e₀ e₁) f

/-- `xL_tenZ_icW_congrR` in the hom form: the right block word replaced by a `braids`-equal one, the context unchanged. -/
theorem xL_tenZ_C_icW_congrR_hom {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v v' : Word t t')
    (post : Word (s'.tensor t') b) (hv : v.braids = v'.braids)
    (e₀ : (pre.comp ((icTgt u v).comp post)).braids = (pre.comp ((icTgt u v').comp post)).braids)
    (e₁ : (pre.comp ((icSrc u v').comp post)).braids = (pre.comp ((icSrc u v).comp post)).braids)
    {Ω : a.eval ⟶ b.eval} (f : (pre.comp ((icSrc u v).comp post)).eval ⟶ Ω) :
    (ctxIso pre (icW u v) post).hom ≫ f = (rebr _ _ e₀).hom ≫ (ctxIso pre (icW u v') post).hom ≫ (rebr _ _ e₁).hom ≫ f :=
  xL_tenZ_atom_hom (icW u v) pre post (icW u v') pre post e₀ e₁ (xL_tenZ_icW_congrR pre u v v' post hv (id rfl) (id rfl) e₀ e₁) f

end TwoDualizableData

end Cattrace
