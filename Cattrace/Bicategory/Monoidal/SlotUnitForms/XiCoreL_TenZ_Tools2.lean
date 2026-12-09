import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcLeftTools

/-! # `XiCoreL_TenZ_Tools2`: more hom-level tools for the TenZ squares (G2 acfe, 2026-10-27)

For the boundary sites (class B of xiL/tenz/notes/PLAN.md §5): a letter passing a converted letter `⟦1▷7⟧`/`⟦1▷Zb⟧`. The interchange
`icW u v` (the right block `v` moving left past the left block `u`) is compared across the bracketings of its left block:
* `xL_tenZ_icW_moves`: braid-free moves `m₁`, `m₂` around the left block go into the context (`icW_comp_left_rebrConj` twice and
  `icW_braidfree_eq_rebr`);
* `xL_tenZ_icW_congrL`: the left block may be replaced by any braid-equal word of the same type (`icW_natural_left_rebrConj` at a
  bookkeeping cell);
* `xL_tenZ_atom_hom`: any single-atom transport identity, read at the hom level with a continuation. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section AtomHom

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- A single-atom transport identity (an atom in its context equals another atom in another context, on the first atom's own words)
read at the hom level with a continuation: the rewriting rule for the hom normal form. -/
theorem xL_tenZ_atom_hom {a b m n m' n' : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (P : Word a m) (Q : Word n b)
    {ws' wt' : Word m' n'} (η' : ws'.eval ≅ wt'.eval) (P' : Word a m') (Q' : Word n' b)
    (hs : (P.comp (ws.comp Q)).braids = (P'.comp (ws'.comp Q')).braids)
    (ht : (P'.comp (wt'.comp Q')).braids = (P.comp (wt.comp Q)).braids)
    (H : rebrConj (P.comp (ws.comp Q)) (P.comp (wt.comp Q)) (ctxIso P η Q) (id rfl) (id rfl) =
      rebrConj (P.comp (ws.comp Q)) (P.comp (wt.comp Q)) (ctxIso P' η' Q') hs ht)
    {Ω : a.eval ⟶ b.eval} (f : (P.comp (wt.comp Q)).eval ⟶ Ω) :
    (ctxIso P η Q).hom ≫ f = (rebr _ _ hs).hom ≫ (ctxIso P' η' Q').hom ≫ (rebr _ _ ht).hom ≫ f := by
  have h := congrArg Iso.hom H
  simp only [rebrConj_hom, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc] at h
  rw [reassoc_of% h]

end AtomHom

section Moves

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s₁ s₂ s' t t' : Obj B} (pre : Word a (s.tensor t)) (m₁ : Word s s₁) (c : Word s₁ s₂) (m₂ : Word s₂ s') (v : Word t t')
  (post : Word (s'.tensor t') b)

/-- Braid-free moves around the left block of an interchange are bookkeeping: they move into the context. -/
theorem xL_tenZ_icW_moves (hm₁ : m₁.braids = []) (hm₂ : m₂.braids = []) (e₁ : (icTgt m₁ v).braids = (icSrc m₁ v).braids)
    (e₂ : (icTgt m₂ v).braids = (icSrc m₂ v).braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt (m₁.comp (c.comp m₂)) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (m₁.comp (c.comp m₂)) v).comp post)).braids = y.braids)
    (h₁' : x.braids = ((pre.comp (Word.whiskerR m₁ t)).comp ((icTgt c v).comp ((Word.whiskerR m₂ t').comp post))).braids)
    (h₂' : ((pre.comp (Word.whiskerR m₁ t)).comp ((icSrc c v).comp ((Word.whiskerR m₂ t').comp post))).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW (m₁.comp (c.comp m₂)) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerR m₁ t)) (icW c v) ((Word.whiskerR m₂ t').comp post)) h₁' h₂' := by
  rw [icW_comp_left_rebrConj pre m₁ (c.comp m₂) v post (M := icTgt₁ pre m₁ (c.comp m₂) v post) _ _ rfl
      (braids_icTgt₁ pre m₁ (c.comp m₂) v post)]
  rw [icW_comp_left_rebrConj (pre.comp (Word.whiskerR m₁ t)) c m₂ v post (M := icTgt₁ (pre.comp (Word.whiskerR m₁ t)) c m₂ v post) _ _ rfl
      (braids_icTgt₁ (pre.comp (Word.whiskerR m₁ t)) c m₂ v post)]
  rw [icW_braidfree_eq_rebr v m₁ hm₁ e₁, icW_braidfree_eq_rebr v m₂ hm₂ e₂, ctxIso_rebr, ctxIso_rebr,
    rebrConj_eq_rebr _ _ rfl, rebrConj_eq_rebr _ _ rfl, rebr_trans_rebrConj, rebrConj_trans_rebr]

end Moves

section CongrL

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u u' : Word s s') (v : Word t t') (post : Word (s'.tensor t') b)

/-- The left block of an interchange may be replaced by a braid-equal word of the same type (the naturality of the interchange at
the bookkeeping cell between the two). -/
theorem xL_tenZ_icW_congrL (hu : u.braids = u'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre.comp ((icTgt u' v).comp post)).braids) (h₂' : (pre.comp ((icSrc u' v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW u v) post) h₁ h₂ = rebrConj x y (ctxIso pre (icW u' v) post) h₁' h₂' := by
  have e := icW_natural_left_rebrConj pre (rebr u u' hu) v post (A := x)
    (M := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post))
    (M' := pre.comp ((Word.whiskerR u' t).comp ((Word.whiskerL s' v).comp post))) (C := y) h₁ (braids_nat_tgt pre v post u) rfl
    ((braids_nat_tgt pre v post u').symm.trans h₂') rfl (braids_nat_src pre v post u').symm
  have r₁ : trW (rebr u u' hu) t' = rebr (Word.whiskerR u t') (Word.whiskerR u' t') (braids_whiskerR hu t') :=
    (rebr_whiskerR u u' t' hu _).symm
  have r₂ : trW (rebr u u' hu) t = rebr (Word.whiskerR u t) (Word.whiskerR u' t) (braids_whiskerR hu t) :=
    (rebr_whiskerR u u' t hu _).symm
  rw [r₁, r₂, ctxIso_rebr, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebrConj_eq_rebr _ _ rfl, rebrConj_trans_rebr,
    rebr_trans_rebrConj] at e
  exact e

end CongrL

section CongrR

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v v' : Word t t') (post : Word (s'.tensor t') b)

/-- The right block of an interchange may be replaced by a braid-equal word of the same type (`icW_natural_right_rebrConj` at the
bookkeeping cell between the two). -/
theorem xL_tenZ_icW_congrR (hv : v.braids = v'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre.comp ((icTgt u v').comp post)).braids) (h₂' : (pre.comp ((icSrc u v').comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW u v) post) h₁ h₂ = rebrConj x y (ctxIso pre (icW u v') post) h₁' h₂' := by
  have e := icW_natural_right_rebrConj pre u (rebr v v' hv) post (A := x) (M := pre.comp ((icSrc u v).comp post))
    (M' := pre.comp ((icTgt u v').comp post)) (C := y) h₁ rfl (braids_natR_src pre u post v)
    ((braids_natR_src pre u post v').symm.trans h₂') (h₁.trans (braids_natR_tgt pre u post v)) (braids_natR_tgt pre u post v').symm
    rfl h₂'
  have r₁ : tlW s (rebr v v' hv) = rebr (Word.whiskerL s v) (Word.whiskerL s v') (braids_whiskerL s hv) :=
    (rebr_whiskerL s v v' hv _).symm
  have r₂ : tlW s' (rebr v v' hv) = rebr (Word.whiskerL s' v) (Word.whiskerL s' v') (braids_whiskerL s' hv) :=
    (rebr_whiskerL s' v v' hv _).symm
  rw [r₁, r₂, ctxIso_rebr, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebrConj_eq_rebr _ _ rfl, rebrConj_trans_rebr,
    rebr_trans_rebrConj] at e
  exact e

end CongrR

section Shift

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (Q : Obj B) (pre : Word a ((s.tensor Q).tensor t)) (u : Word s s') (v : Word t t')
  (post : Word ((s'.tensor Q).tensor t') b)

/-- `icW_shift_inert` in a `rebrConj` context: the inert strand `Q` between the blocks joins the right block, the split moved across
the associators (the `icW` twin of `rebrConj_icW'_shift_inert`). -/
theorem xL_tenZ_icW_shift
    (e₁ : (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids)
    (e₂ : ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt (Word.whiskerR u Q) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (Word.whiskerR u Q) v).comp post)).braids = y.braids)
    (h₁' : x.braids = ((pre.comp (Word.assoc s Q t)).comp ((icTgt u (Word.whiskerL Q v)).comp ((Word.assocInv s' Q t').comp post))).braids)
    (h₂' : ((pre.comp (Word.assoc s Q t)).comp ((icSrc u (Word.whiskerL Q v)).comp ((Word.assocInv s' Q t').comp post))).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW (Word.whiskerR u Q) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.assoc s Q t)) (icW u (Word.whiskerL Q v)) ((Word.assocInv s' Q t').comp post)) h₁' h₂' := by
  rw [icW_shift_inert u Q v e₁ e₂, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

end Shift

section HomForms

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `icW_natural_left_rebrConj` at the hom level, on its own stations: `icW u v` then `η` on the left block (after `v`) is `η`
before `v` then `icW u' v`. -/
theorem xL_tenZ_natL_hom {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) {u u' : Word s s'} (η : u.eval ≅ u'.eval) (v : Word t t')
    (post : Word (s'.tensor t') b) :
    (ctxIso pre (icW u v) post).hom ≫
      (rebr (pre.comp ((icSrc u v).comp post)) ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post))
        (braids_nat_tgt pre v post u)).hom ≫
      (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post).hom =
    (rebr (pre.comp ((icTgt u v).comp post)) (pre.comp ((Word.whiskerR u t).comp ((Word.whiskerL s' v).comp post)))
        (braids_nat_src pre v post u)).hom ≫
      (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)).hom ≫
      (rebr (pre.comp ((Word.whiskerR u' t).comp ((Word.whiskerL s' v).comp post))) (pre.comp ((icTgt u' v).comp post))
        (braids_nat_src pre v post u').symm).hom ≫
      (ctxIso pre (icW u' v) post).hom ≫
      (rebr (pre.comp ((icSrc u' v).comp post)) ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post))
        (braids_nat_tgt pre v post u')).hom := by
  have h := congrArg Iso.hom (icW_natural_left_rebrConj pre η v post (A := pre.comp ((icTgt u v).comp post))
    (M := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post)) (M' := pre.comp ((icTgt u' v).comp post))
    (C := (pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post)) rfl (braids_nat_tgt pre v post u) rfl rfl
    (braids_nat_src pre v post u').symm rfl)
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h
  exact h

/-- `icW_comp_left_rebrConj` at the hom level, on its own stations: `v` left past `u₁ ⊙ u₂` is `v` left past `u₂`, then past `u₁`. -/
theorem xL_tenZ_compL_hom {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
    (post : Word (s''.tensor t') b) :
    (ctxIso pre (icW (u₁.comp u₂) v) post).hom =
      (rebr (pre.comp ((icTgt (u₁.comp u₂) v).comp post)) (icSrc₁ pre u₁ u₂ v post) (braids_icSrc₁ pre u₁ u₂ v post)).hom ≫
        (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW u₂ v) post).hom ≫
        (rebr (icTgt₁ pre u₁ u₂ v post) (icSrc₂ pre u₁ u₂ v post) (braids_icTgt₁ pre u₁ u₂ v post)).hom ≫
        (ctxIso pre (icW u₁ v) ((Word.whiskerR u₂ t').comp post)).hom ≫
        (rebr (icTgt₂ pre u₁ u₂ v post) (pre.comp ((icSrc (u₁.comp u₂) v).comp post)) (braids_icTgt₂ pre u₁ u₂ v post)).hom := by
  have h := congrArg Iso.hom (icW_comp_left_rebrConj pre u₁ u₂ v post (A := pre.comp ((icTgt (u₁.comp u₂) v).comp post))
    (M := icTgt₁ pre u₁ u₂ v post) (C := pre.comp ((icSrc (u₁.comp u₂) v).comp post)) rfl rfl rfl (braids_icTgt₁ pre u₁ u₂ v post))
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h
  exact h

/-- `icW'_comp_right_rebrConj` at the hom level, on its own stations: `u` left past `v₁ ⊙ v₂` is `u` left past `v₂`, then past `v₁`. -/
theorem xL_tenZ_compR_hom {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
    (post : Word (s'.tensor t'') b) :
    (ctxIso pre (icW' u (v₁.comp v₂)) post).hom =
      (rebr (pre.comp ((icSrc u (v₁.comp v₂)).comp post)) (icSrcR₁ pre u v₁ v₂ post) (braids_icSrcR₁ pre u v₁ v₂ post)).hom ≫
        (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) post).hom ≫
        (rebr (icTgtR₁ pre u v₁ v₂ post) (icSrcR₂ pre u v₁ v₂ post) (braids_icTgtR₁ pre u v₁ v₂ post)).hom ≫
        (ctxIso pre (icW' u v₁) ((Word.whiskerL s' v₂).comp post)).hom ≫
        (rebr (icTgtR₂ pre u v₁ v₂ post) (pre.comp ((icTgt u (v₁.comp v₂)).comp post)) (braids_icTgtR₂ pre u v₁ v₂ post)).hom := by
  have h := congrArg Iso.hom (icW'_comp_right_rebrConj pre u v₁ v₂ post (A := pre.comp ((icSrc u (v₁.comp v₂)).comp post))
    (M := icTgtR₁ pre u v₁ v₂ post) (C := pre.comp ((icTgt u (v₁.comp v₂)).comp post)) rfl rfl rfl (braids_icTgtR₁ pre u v₁ v₂ post))
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h
  exact h

end HomForms

section CongrRPrimed

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v v' : Word t t') (post : Word (s'.tensor t') b)

/-- The right block of `icW'` may be replaced by a braid-equal word of the same type. -/
theorem xL_tenZ_icW'_congrR (hv : v.braids = v'.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre.comp ((icSrc u v').comp post)).braids) (h₂' : (pre.comp ((icTgt u v').comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' u v) post) h₁ h₂ = rebrConj x y (ctxIso pre (icW' u v') post) h₁' h₂' := by
  have e := icW'_natural_right_rebrConj pre u (rebr v v' hv) post (A := x) (M := pre.comp ((icTgt u v).comp post))
    (M' := pre.comp ((icSrc u v').comp post)) (C := y) h₁ rfl (braids_natR_tgt pre u post v)
    ((braids_natR_tgt pre u post v').symm.trans h₂') (braids_natR_src pre u post v').symm rfl
  have r₁ : tlW s' (rebr v v' hv) = rebr (Word.whiskerL s' v) (Word.whiskerL s' v') (braids_whiskerL s' hv) :=
    (rebr_whiskerL s' v v' hv _).symm
  have r₂ : tlW s (rebr v v' hv) = rebr (Word.whiskerL s v) (Word.whiskerL s v') (braids_whiskerL s hv) :=
    (rebr_whiskerL s v v' hv _).symm
  rw [r₁, r₂, ctxIso_rebr, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebrConj_eq_rebr _ _ rfl, rebrConj_trans_rebr,
    rebr_trans_rebrConj] at e
  exact e

end CongrRPrimed

end TwoDualizableData

end Cattrace
