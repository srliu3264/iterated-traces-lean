import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift

/-! # `XiCoreL_AlignTools`: the factor rewrites that align a generated `rebrConj` atom with its hole-template factor

Tool module (G3 worker a8b00, 2026-10-27; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools`, prefix `xLal_`) for the
`XiCoreL_Tmpl*Eq` theorems (`XiCoreL_TmplB2Eq` first): G4's generated Compare chains, written as `rebrConj Mᵢ₋₁ Mᵢ (ctxIso preᵢ ηᵢ postᵢ)` atoms
(a450e's segment emitter), differ from the hole-template factors (`XiCoreL_TmplB2_1 … 4`) in the SHAPE of the atom only — the whiskering
object `tlW (P ⊗ P') η` against the per-strand `tlW P (tlW P' η)`, and the block split of an interchange (`icW' u v` with an inert strand
inside `u` against the template's letter blocks) — and in the bookkeeping words of the contexts, which have the same braids. The lemmas
here are generic in the words and are applied by `rw`; every braids side condition they leave is closed by `simp only [Word.braids, …]`
on concrete words. All are equalities of `rebrConj x y (ctxIso pre η post) h₁ h₂` with `x y` and the contexts free.

* `xLal_tl_split₀/₁/₂`: `tlW (P ⊗ P') η` at depth 0, 1, 2 under left whiskerings becomes `tlW P (tlW P' η)`, the associator and its
  inverse moved into the context (`rebrConj_tl_tl_assoc`, lifted by `rebrConj_lift_tlW`).
* `xLal_ctx_icW_rebr_blocks` / `xLal_ctx_icW'_rebr_blocks`: the blocks of an interchange replaced by braids-equal words of the same types
  (naturality of the interchange in both blocks under `rebr`).
* `xLal_ctx_icW_conj` / `xLal_ctx_icW'_conj`: braid-free conjugators `bkL ⊙ w ⊙ bkR` of the left block peeled into the context
  (`icW_comp_left_rebrConj`, `icW_braidfree_eq_rebr`).
* `xLal_ctx_icW_shift` / `xLal_ctx_icW'_shift`: an inert strand `Q` moved from the left block to the right block
  (`icW_shift_inert` of `IcBlockShift`, in a context).
* `xLal_shift`, `xLal_shift_last`: re-stationing a `rebr ≪≫ rebrConj ≪≫ …` chain (the assembly).
* `xLal_rebrConj_rebr`, `xLal_ctx_symm`, `xLal_rebr_trans_assoc`: small helpers. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Helpers

variable {s t : Obj B}

/-- `rebrConj` of a `rebr` is a `rebr`. -/
theorem xLal_rebrConj_rebr {a b a' b' : Word s t} (h : a'.braids = b'.braids) (h₁ : a.braids = a'.braids)
    (h₂ : b'.braids = b.braids) :
    rebrConj a b (rebr a' b' h) h₁ h₂ = rebr a b (h₁.trans (h.trans h₂)) := by
  unfold rebrConj; rw [rebr_trans, rebr_trans]

/-- A `rebrConj` of an inverted atom in a context is the inverse of the `rebrConj` of the atom. -/
theorem xLal_ctx_symm {a m n b : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word a m) (post : Word n b)
    {x y : Word a b} (h₁ : x.braids = (pre.comp (wt.comp post)).braids) (h₂ : (pre.comp (ws.comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre η.symm post) h₁ h₂ = (rebrConj y x (ctxIso pre η post) h₂.symm h₁.symm).symm := by
  rw [rebrConj_symm, ctxIso_symm]

end Helpers

/-! ## The whiskering object split -/

section TlSplit

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_split (P P' : Obj B) (w : Word m n) {a b : Obj B} (pre : Word a ((P.tensor P').tensor m))
    (post : Word ((P.tensor P').tensor n) b) :
    (pre.comp ((Word.whiskerL (P.tensor P') w).comp post)).braids =
      ((pre.comp (Word.assoc P P' m)).comp
        ((Word.whiskerL P (Word.whiskerL P' w)).comp ((Word.assocInv P P' n).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_assoc_pad (P P' : Obj B) {n b : Obj B} (post : Word ((P.tensor P').tensor n) b) :
    post.braids = ((Word.assoc P P' n).comp ((Word.assocInv P P' n).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]

/-- Depth 0: `tlW (P ⊗ P') η` in a context is `tlW P (tlW P' η)` with the associator in the context. -/
theorem xLal_tl_split₀ (P P' : Obj B) {a b : Obj B} (pre : Word a ((P.tensor P').tensor m))
    (post : Word ((P.tensor P').tensor n) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (P.tensor P') ws).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL (P.tensor P') wt).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (P.tensor P') η) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.assoc P P' m)) (tlW P (tlW P' η)) ((Word.assocInv P P' n).comp post))
        (h₁.trans (xLal_braids_tl_split P P' ws pre post)) ((xLal_braids_tl_split P P' wt pre post).symm.trans h₂) := by
  rw [rebrConj_ctx' (tlW (P.tensor P') η) pre ((Word.assoc P P' n).comp ((Word.assocInv P P' n).comp post)) rfl
    (xLal_braids_assoc_pad P P' post), rebrConj_tl_tl_assoc]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_split₁ (Q P P' : Obj B) (w : Word m n) {a b : Obj B} (pre : Word a (Q.tensor ((P.tensor P').tensor m)))
    (post : Word (Q.tensor ((P.tensor P').tensor n)) b) :
    (pre.comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') w)).comp post)).braids =
      ((pre.comp (Word.whiskerL Q (Word.assoc P P' m))).comp
        ((Word.whiskerL Q (Word.whiskerL P (Word.whiskerL P' w))).comp ((Word.whiskerL Q (Word.assocInv P P' n)).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_wl_id_pad_pre (Q : Obj B) {a m : Obj B} (pre : Word a (Q.tensor m)) :
    pre.braids = (pre.comp (Word.whiskerL Q (Word.id m))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_wl_id_pad_post (Q : Obj B) {n b : Obj B} (post : Word (Q.tensor n) b) :
    post.braids = ((Word.whiskerL Q (Word.id n)).comp post).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]

set_option linter.unusedSimpArgs false in
/-- The depth-0 split with trivial context, in the shape `rebrConj_lift_tlW` wants. -/
theorem xLal_tl_split_bare (P P' : Obj B) :
    rebrConj ((Word.id _).comp ((Word.whiskerL (P.tensor P') ws).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL (P.tensor P') wt).comp (Word.id _)))
        (ctxIso (Word.id _) (tlW (P.tensor P') η) (Word.id _)) (id rfl) (id rfl) =
      rebrConj ((Word.id _).comp ((Word.whiskerL (P.tensor P') ws).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL (P.tensor P') wt).comp (Word.id _)))
        (ctxIso (Word.assoc P P' m) (tlW P (tlW P' η)) (Word.assocInv P P' n))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  rw [xLal_tl_split₀ η P P' (Word.id _) (Word.id _),
    rebrConj_ctx' (tlW P (tlW P' η)) (Word.assoc P P' m) (Word.assocInv P P' n)
      (by simp only [Word.braids, Word.braidsAux, List.nil_append]) (by simp only [Word.braids, Word.braidsAux, List.append_nil])]

set_option linter.unusedSimpArgs false in
/-- Depth 1: under `tlW Q`. -/
theorem xLal_tl_split₁ (Q P P' : Obj B) {a b : Obj B} (pre : Word a (Q.tensor ((P.tensor P').tensor m)))
    (post : Word (Q.tensor ((P.tensor P').tensor n)) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') ws)).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') wt)).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q (tlW (P.tensor P') η)) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q (Word.assoc P P' m))) (tlW Q (tlW P (tlW P' η)))
          ((Word.whiskerL Q (Word.assocInv P P' n)).comp post))
        (h₁.trans (xLal_braids_tl_split₁ Q P P' ws pre post)) ((xLal_braids_tl_split₁ Q P P' wt pre post).symm.trans h₂) := by
  rw [rebrConj_ctx' (tlW Q (tlW (P.tensor P') η)) (pre.comp (Word.whiskerL Q (Word.id _))) ((Word.whiskerL Q (Word.id _)).comp post)
    (xLal_braids_wl_id_pad_pre Q pre) (xLal_braids_wl_id_pad_post Q post)]
  exact rebrConj_lift_tlW Q (tlW (P.tensor P') η) (Word.id _) (Word.id _) pre post (tlW P (tlW P' η)) (Word.assoc P P' m)
    (Word.assocInv P P' n)
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (xLal_tl_split_bare η P P') _ _ _ _

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_split₂ (Q₁ Q₂ P P' : Obj B) (w : Word m n) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor ((P.tensor P').tensor m)))) (post : Word (Q₁.tensor (Q₂.tensor ((P.tensor P').tensor n))) b) :
    (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') w))).comp post)).braids =
      ((pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m)))).comp
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P (Word.whiskerL P' w)))).comp
          ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n))).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The depth-1 split with trivial outer context, in the shape `rebrConj_lift_tlW` wants. -/
theorem xLal_tl_split₁_bare (Q P P' : Obj B) :
    rebrConj ((Word.id _).comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') ws)).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') wt)).comp (Word.id _)))
        (ctxIso (Word.id _) (tlW Q (tlW (P.tensor P') η)) (Word.id _)) (id rfl) (id rfl) =
      rebrConj ((Word.id _).comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') ws)).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q (Word.whiskerL (P.tensor P') wt)).comp (Word.id _)))
        (ctxIso (Word.whiskerL Q (Word.assoc P P' m)) (tlW Q (tlW P (tlW P' η))) (Word.whiskerL Q (Word.assocInv P P' n)))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  rw [xLal_tl_split₁ η Q P P' (Word.id _) (Word.id _),
    rebrConj_ctx' (tlW Q (tlW P (tlW P' η))) (Word.whiskerL Q (Word.assoc P P' m)) (Word.whiskerL Q (Word.assocInv P P' n))
      (by simp only [Word.braids, Word.braidsAux, List.nil_append]) (by simp only [Word.braids, Word.braidsAux, List.append_nil])]

set_option linter.unusedSimpArgs false in
/-- Depth 2: under `tlW Q₁ (tlW Q₂ ·)`. -/
theorem xLal_tl_split₂ (Q₁ Q₂ P P' : Obj B) {a b : Obj B} (pre : Word a (Q₁.tensor (Q₂.tensor ((P.tensor P').tensor m))))
    (post : Word (Q₁.tensor (Q₂.tensor ((P.tensor P').tensor n))) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') ws))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') wt))).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (tlW (P.tensor P') η))) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m))))
          (tlW Q₁ (tlW Q₂ (tlW P (tlW P' η)))) ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n))).comp post))
        (h₁.trans (xLal_braids_tl_split₂ Q₁ Q₂ P P' ws pre post))
        ((xLal_braids_tl_split₂ Q₁ Q₂ P P' wt pre post).symm.trans h₂) := by
  rw [rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW (P.tensor P') η))) (pre.comp (Word.whiskerL Q₁ (Word.id _)))
    ((Word.whiskerL Q₁ (Word.id _)).comp post) (xLal_braids_wl_id_pad_pre Q₁ pre) (xLal_braids_wl_id_pad_post Q₁ post)]
  exact rebrConj_lift_tlW Q₁ (tlW Q₂ (tlW (P.tensor P') η)) (Word.id _) (Word.id _) pre post (tlW Q₂ (tlW P (tlW P' η)))
    (Word.whiskerL Q₂ (Word.assoc P P' m)) (Word.whiskerL Q₂ (Word.assocInv P P' n))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (xLal_tl_split₁_bare η Q₂ P P') _ _ _ _

end TlSplit

/-! ## Interchanges -/

section Interchanges

variable {s s' t t' : Obj B}

/-- `rebr` composed under a right-nested continuation. -/
theorem xLal_rebr_trans_assoc {a b c : Word s t} (h₁ : a.braids = b.braids) (h₂ : b.braids = c.braids) {Z : s.eval ⟶ t.eval}
    (R : c.eval ≅ Z) : rebr a b h₁ ≪≫ (rebr b c h₂ ≪≫ R) = rebr a c (h₁.trans h₂) ≪≫ R := by
  rw [← Iso.trans_assoc, rebr_trans]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xLal_braids_icTgt_blocks {u u' : Word s s'} {v v' : Word t t'} (hu : u.braids = u'.braids) (hv : v.braids = v'.braids) :
    (icTgt u v).braids = (icTgt u' v').braids :=
  (braids_compR (braids_whiskerR hu t) (Word.whiskerL s' v)).trans (braids_compL (Word.whiskerR u' t) (braids_whiskerL s' hv))

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xLal_braids_icSrc_blocks {u u' : Word s s'} {v v' : Word t t'} (hu : u.braids = u'.braids) (hv : v.braids = v'.braids) :
    (icSrc u v).braids = (icSrc u' v').braids :=
  (braids_compR (braids_whiskerL s hv) (Word.whiskerR u t')).trans (braids_compL (Word.whiskerL s v') (braids_whiskerR hu t'))

/-- **The interchange is natural under `rebr` of its blocks**: the blocks replaced by braids-equal words of the same types. -/
theorem xLal_icW_rebr_blocks {u u' : Word s s'} {v v' : Word t t'} (hu : u.braids = u'.braids) (hv : v.braids = v'.braids) :
    icW u v = rebrConj (icTgt u v) (icSrc u v) (icW u' v') (xLal_braids_icTgt_blocks hu hv) (xLal_braids_icSrc_blocks hu hv).symm := by
  have e₁ := icW_natural_left (rebr u u' hu) v
  have e₂ := icW_natural_right u' (rebr v v' hv)
  have r₁ : wrIso (trW (rebr u u' hu) t) (Word.whiskerL s' v) =
      rebr (icTgt u v) (icTgt u' v) (braids_compR (braids_whiskerR hu t) _) := by
    rw [rebr_compR _ _ _ (braids_whiskerR hu t), rebr_whiskerR _ _ _ hu]
  have r₂ : wlIso (Word.whiskerL s v) (trW (rebr u u' hu) t') =
      rebr (icSrc u v) (icSrc u' v) (braids_compL _ (braids_whiskerR hu t')) := by
    rw [rebr_compL _ _ _ (braids_whiskerR hu t'), rebr_whiskerR _ _ _ hu]
  have r₃ : wlIso (Word.whiskerR u' t) (tlW s' (rebr v v' hv)) =
      rebr (icTgt u' v) (icTgt u' v') (braids_compL _ (braids_whiskerL s' hv)) := by
    rw [rebr_compL _ _ _ (braids_whiskerL s' hv), rebr_whiskerL _ _ _ hv]
  have r₄ : wrIso (tlW s (rebr v v' hv)) (Word.whiskerR u' t') =
      rebr (icSrc u' v) (icSrc u' v') (braids_compR (braids_whiskerL s hv) _) := by
    rw [rebr_compR _ _ _ (braids_whiskerL s hv), rebr_whiskerL _ _ _ hv]
  rw [r₁, r₂] at e₁
  rw [r₃, r₄] at e₂
  have e : icW u v ≪≫ (rebr (icSrc u v) (icSrc u' v) (braids_compL _ (braids_whiskerR hu t')) ≪≫
      rebr (icSrc u' v) (icSrc u' v') (braids_compR (braids_whiskerL s hv) _)) =
      rebr (icTgt u v) (icTgt u' v) (braids_compR (braids_whiskerR hu t) _) ≪≫
        (rebr (icTgt u' v) (icTgt u' v') (braids_compL _ (braids_whiskerL s' hv)) ≪≫ icW u' v') := by
    rw [← Iso.trans_assoc, e₁, Iso.trans_assoc, e₂]
  have g : icW u v = (rebr (icTgt u v) (icTgt u' v) (braids_compR (braids_whiskerR hu t) _) ≪≫
      (rebr (icTgt u' v) (icTgt u' v') (braids_compL _ (braids_whiskerL s' hv)) ≪≫ icW u' v')) ≪≫
      (rebr (icSrc u v) (icSrc u' v) (braids_compL _ (braids_whiskerR hu t')) ≪≫
        rebr (icSrc u' v) (icSrc u' v') (braids_compR (braids_whiskerL s hv) _)).symm := by
    rw [← e, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [g]
  unfold rebrConj
  simp only [Iso.trans_assoc, xLal_rebr_trans_assoc, rebr_trans, rebr_symm]

/-- `xLal_icW_rebr_blocks` in a context. -/
theorem xLal_ctx_icW_rebr_blocks {u u' : Word s s'} {v v' : Word t t'} (hu : u.braids = u'.braids) (hv : v.braids = v'.braids)
    {a b : Obj B} (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW u v) post) h₁ h₂ =
      rebrConj x y (ctxIso pre (icW u' v') post)
        (h₁.trans (braids_compL pre (braids_compR (xLal_braids_icTgt_blocks hu hv) post)))
        ((braids_compL pre (braids_compR (xLal_braids_icSrc_blocks hu hv) post)).symm.trans h₂) := by
  rw [xLal_icW_rebr_blocks hu hv, ctxIso_rebrConj, rebrConj_conj]

/-- `xLal_icW_rebr_blocks` in a context, for the direction `icW'`. -/
theorem xLal_ctx_icW'_rebr_blocks {u u' : Word s s'} {v v' : Word t t'} (hu : u.braids = u'.braids) (hv : v.braids = v'.braids)
    {a b : Obj B} (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' u v) post) h₁ h₂ =
      rebrConj x y (ctxIso pre (icW' u' v') post)
        (h₁.trans (braids_compL pre (braids_compR (xLal_braids_icSrc_blocks hu hv) post)))
        ((braids_compL pre (braids_compR (xLal_braids_icTgt_blocks hu hv) post)).symm.trans h₂) := by
  rw [← icW_symm u v, xLal_ctx_symm, xLal_ctx_icW_rebr_blocks hu hv, rebrConj_symm, ctxIso_symm, icW_symm]

/-! ### Braid-free conjugators of the left block, peeled into the context -/

section Conj

variable {s₀ s₀' : Obj B} (bkL : Word s s₀) (w : Word s₀ s₀') (bkR : Word s₀' s') (v : Word t t')

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_icfree (bk : Word s s') (hb : bk.braids = []) (hs : s.strands = s'.strands) :
    (icTgt bk v).braids = (icSrc bk v).braids := by
  have hb' : bk.braidsAux [] = [] := hb
  simp only [icTgt, icSrc, Word.braids, Word.braidsAux, hb', hs, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_conj_tgt (hL : bkL.braids = []) (hR : bkR.braids = []) (hsR : s₀'.strands = s'.strands) {a b : Obj B}
    (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) :
    (pre.comp ((icTgt (bkL.comp (w.comp bkR)) v).comp post)).braids =
      ((pre.comp (Word.whiskerR bkL t)).comp ((icTgt w v).comp ((Word.whiskerR bkR t').comp post))).braids := by
  have hL' : bkL.braidsAux [] = [] := hL
  have hR' : bkR.braidsAux [] = [] := hR
  simp only [icTgt, Word.braids, Word.braidsAux, hL', hR', hsR, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_conj_src (hL : bkL.braids = []) (hR : bkR.braids = []) (hsL : s.strands = s₀.strands) {a b : Obj B}
    (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) :
    (pre.comp ((icSrc (bkL.comp (w.comp bkR)) v).comp post)).braids =
      ((pre.comp (Word.whiskerR bkL t)).comp ((icSrc w v).comp ((Word.whiskerR bkR t').comp post))).braids := by
  have hL' : bkL.braidsAux [] = [] := hL
  have hR' : bkR.braidsAux [] = [] := hR
  simp only [icSrc, Word.braids, Word.braidsAux, hL', hR', hsL, List.append_assoc, List.nil_append, List.append_nil]

/-- **Braid-free conjugators of the left block are context**: `icW (bkL ⊙ w ⊙ bkR) v` in a context is `icW w v` in the
context extended by `bkL ▷ t` and `bkR ▷ t'`. -/
theorem xLal_ctx_icW_conj (hL : bkL.braids = []) (hR : bkR.braids = []) (hsL : s.strands = s₀.strands)
    (hsR : s₀'.strands = s'.strands) {a b : Obj B} (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icTgt (bkL.comp (w.comp bkR)) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (bkL.comp (w.comp bkR)) v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW (bkL.comp (w.comp bkR)) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerR bkL t)) (icW w v) ((Word.whiskerR bkR t').comp post))
        (h₁.trans (xLal_braids_conj_tgt bkL w bkR v hL hR hsR pre post))
        ((xLal_braids_conj_src bkL w bkR v hL hR hsL pre post).symm.trans h₂) := by
  rw [icW_comp_left_rebrConj pre bkL (w.comp bkR) v post h₁ h₂ rfl (braids_icTgt₁ pre bkL (w.comp bkR) v post),
    icW_comp_left_rebrConj (pre.comp (Word.whiskerR bkL t)) w bkR v post _ _ rfl (braids_icTgt₁ _ w bkR v post),
    icW_braidfree_eq_rebr v bkR hR (xLal_braids_icfree v bkR hR hsR), icW_braidfree_eq_rebr v bkL hL (xLal_braids_icfree v bkL hL hsL),
    ctxIso_rebr, ctxIso_rebr, xLal_rebrConj_rebr, xLal_rebrConj_rebr, Iso.trans_assoc, rebrConj_trans_rebr, rebr_trans_rebrConj]

/-- `xLal_ctx_icW_conj` for the direction `icW'`. -/
theorem xLal_ctx_icW'_conj (hL : bkL.braids = []) (hR : bkR.braids = []) (hsL : s.strands = s₀.strands)
    (hsR : s₀'.strands = s'.strands) {a b : Obj B} (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((icSrc (bkL.comp (w.comp bkR)) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (bkL.comp (w.comp bkR)) v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (bkL.comp (w.comp bkR)) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerR bkL t)) (icW' w v) ((Word.whiskerR bkR t').comp post))
        (h₁.trans (xLal_braids_conj_src bkL w bkR v hL hR hsL pre post))
        ((xLal_braids_conj_tgt bkL w bkR v hL hR hsR pre post).symm.trans h₂) := by
  rw [← icW_symm, xLal_ctx_symm, xLal_ctx_icW_conj bkL w bkR v hL hR hsL hsR pre post, rebrConj_symm, ctxIso_symm, icW_symm]

end Conj

/-! ### An inert strand moved from the left block to the right block -/

section Shift

variable (u : Word s s') (Q : Obj B) (v : Word t t')

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_shift_tgt :
    (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids := by
  simp only [icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_shift_src :
    ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids := by
  simp only [icSrc, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **An inert strand changes blocks** (`icW_shift_inert` in a context): `icW (u ▷ Q) v` is `icW u (Q ◁ v)` between the
associators, which join the context. -/
theorem xLal_ctx_icW_shift {a b : Obj B} (pre : Word a ((s.tensor Q).tensor t)) (post : Word ((s'.tensor Q).tensor t') b)
    {x y : Word a b} (h₁ : x.braids = (pre.comp ((icTgt (Word.whiskerR u Q) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (Word.whiskerR u Q) v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW (Word.whiskerR u Q) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.assoc s Q t)) (icW u (Word.whiskerL Q v)) ((Word.assocInv s' Q t').comp post))
        ((h₁.trans (braids_compL pre (braids_compR (xLal_braids_shift_tgt u Q v) post))).trans
          (braids_nest pre (Word.assoc s Q t) (icTgt u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post))
        ((braids_nest pre (Word.assoc s Q t) (icSrc u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post).symm.trans
          ((braids_compL pre (braids_compR (xLal_braids_shift_src u Q v) post)).trans h₂)) := by
  rw [icW_shift_inert u Q v (xLal_braids_shift_tgt u Q v) (xLal_braids_shift_src u Q v), ctxIso_rebrConj, rebrConj_conj,
    rebrConj_ctx_nest]

/-- `xLal_ctx_icW_shift` for the direction `icW'`. -/
theorem xLal_ctx_icW'_shift {a b : Obj B} (pre : Word a ((s.tensor Q).tensor t)) (post : Word ((s'.tensor Q).tensor t') b)
    {x y : Word a b} (h₁ : x.braids = (pre.comp ((icSrc (Word.whiskerR u Q) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerR u Q) v).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerR u Q) v) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.assoc s Q t)) (icW' u (Word.whiskerL Q v)) ((Word.assocInv s' Q t').comp post))
        ((h₁.trans (braids_compL pre (braids_compR (xLal_braids_shift_src u Q v).symm post))).trans
          (braids_nest pre (Word.assoc s Q t) (icSrc u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post))
        ((braids_nest pre (Word.assoc s Q t) (icTgt u (Word.whiskerL Q v)) (Word.assocInv s' Q t') post).symm.trans
          ((braids_compL pre (braids_compR (xLal_braids_shift_tgt u Q v).symm post)).trans h₂)) := by
  rw [← icW_symm, xLal_ctx_symm, xLal_ctx_icW_shift u Q v pre post, rebrConj_symm, ctxIso_symm, icW_symm]

end Shift

end Interchanges

/-! ## Re-stationing a chain (the assembly of `XiCoreL_Tmpl*Eq`) -/

section Assembly

variable {s t : Obj B}

/-- The `rebr` into a `rebrConj` is absorbed and re-emitted at a new station `b'`: applied along the template chain, it moves the
template's stations `Word.fill A (xL_*W k d)` to G4's stations `M k` one factor at a time. -/
theorem xLal_shift {x a b w₁ w₂ : Word s t} (hx : x.braids = a.braids) (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) {Z : s.eval ⟶ t.eval} (R : b.eval ≅ Z) (b' : Word s t) (k : w₂.braids = b'.braids) :
    rebr x a hx ≪≫ (rebrConj a b η h₁ h₂ ≪≫ R) = rebrConj x b' η (hx.trans h₁) k ≪≫ (rebr b' b (k.symm.trans h₂) ≪≫ R) := by
  rw [rebr_trans_rebrConj_assoc, ← Iso.trans_assoc, rebrConj_trans_rebr]

/-- The last factor: the `rebr` into the last `rebrConj`, followed by the closing `rebr`, re-stationed. -/
theorem xLal_shift_last {x a b c w₁ w₂ : Word s t} (hx : x.braids = a.braids) (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) (hc : b.braids = c.braids) :
    rebr x a hx ≪≫ (rebrConj a b η h₁ h₂ ≪≫ rebr b c hc) = rebrConj x c η (hx.trans h₁) (h₂.trans hc) := by
  rw [rebr_trans_rebrConj_assoc, rebrConj_trans_rebr]

end Assembly

end TwoDualizableData

end Cattrace
