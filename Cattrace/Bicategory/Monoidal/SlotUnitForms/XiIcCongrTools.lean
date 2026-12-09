import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcLeftTools

/-!
# The interchange `icW'` as a function of its blocks (XiIcCongrTools)

Companion of `XiIcLeftTools`: how the transported interchange `rebrConj A C (ctxIso pre (icW' u v) post) h₁ h₂` changes when one
of its blocks is rewritten. All laws are stated with free contexts and free stations, the braids facts of the new context as explicit
hypotheses (`k₁ k₂`, discharged by `simp only [Word.braids, …]` at concrete words) or as explicit terms.

* `icW'_braidfree_right_eq_rebr`, `rebrConj_icW'_braidfree_right`: a braid-free RIGHT block makes the interchange bookkeeping
  (`Cell.interchange u v (Or.inr _)`), the twin of `XiIcLeftTools.icW'_braidfree_eq_rebr`;
* `rebrConj_icW'_congr_left`, `rebrConj_icW'_congr_right`: the transported interchange depends on a block only through its braids:
  the block may be replaced by any braids-equal word with the same ends (`icW'_natural_left/right_rebrConj` at a `rebr` cell);
* `rebrConj_icW'_pre_free`, `rebrConj_icW'_post_free`, `rebrConj_icW'_pre_free_right`, `rebrConj_icW'_post_free_right`: a braid-free
  prefix or suffix of a block moves into the context (`icW'_split_left_rebrConj` / `icW'_comp_right_rebrConj` and the braid-free cases);
* `icW'_rest_left`, `rebrConj_icW'_rest_left`: an inert rest `Q` on the left of both blocks is `U_Q ⊗ −` of the interchange between
  the associators (`IcBlockShift.icW_rest_left` read backwards);
* `rebrConj_tlW_under`: an identity of transported atoms holds under `U_{P₀} ⊗ −` in any context (the lifting inside
  `XiIcLeftTools.rebrConj_tl_tr_swap_under`, stated once).

Provenance: G2 worker aed0, 2026-10-27, written for `xL_reorderParts_AZ` (region AZ of the `XiCoreL` reorder: the re-nesting of the
blocks of `G1` past `G2a^Z` between the slot and the core), reusable by the other Reorder parts and the TenZ block laws. No `sorry`;
axioms: the standard three, and `sorryAx` only through `rebr` (the bookkeeping node `lem_3_fold_braid_compat_assoc_bookkeeping`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section BraidfreeRight

variable {a b s s' t t' : Obj B}

/-- **The interchange `icW'` at a braid-free right block is bookkeeping** (`Cell.interchange u v (Or.inr _)`). -/
theorem icW'_braidfree_right_eq_rebr (w : Word s s') (v : Word t t') (hv : v.braids = [])
    (h : (icSrc w v).braids = (icTgt w v).braids) : icW' w v = rebr (icSrc w v) (icTgt w v) h := by
  rw [rebr_eq_cell (Cell.symm (Cell.interchange w v (Or.inr hv))) h]; rfl

/-- The same in a `rebrConj` context: the factor is a `rebr` between its stations. -/
theorem rebrConj_icW'_braidfree_right (pre : Word a (s.tensor t)) (w : Word s s') (v : Word t t') (post : Word (s'.tensor t') b)
    (hv : v.braids = []) (h : (icSrc w v).braids = (icTgt w v).braids) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc w v).comp post)).braids) (h₂ : (pre.comp ((icTgt w v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' w v) post) h₁ h₂ = rebr A C (h₁.trans ((braids_compL pre (braids_compR h post)).trans h₂)) := by
  rw [icW'_braidfree_right_eq_rebr w v hv h, ctxIso_rebr, rebrConj_rebr]

end BraidfreeRight

section Congr

variable {a b s s' t t' : Obj B}

/-- **The transported interchange depends on the right block only through its braids**: `v` may be replaced by any word `v'` with the
same ends and the same braids (`icW'_natural_right_rebrConj` at `rebr v v'`, the `rebr`s absorbed into the stations). -/
theorem rebrConj_icW'_congr_right (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (hv : v.braids = v'.braids)
    (post : Word (s'.tensor t') b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = C.braids)
    (k₁ : A.braids = (pre.comp ((icSrc u v').comp post)).braids) (k₂ : (pre.comp ((icTgt u v').comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' u v) post) h₁ h₂ = rebrConj A C (ctxIso pre (icW' u v') post) k₁ k₂ := by
  have ht : tlW s' (rebr v v' hv) = rebr (Word.whiskerL s' v) (Word.whiskerL s' v') (braids_whiskerL s' hv) :=
    (rebr_whiskerL s' v v' hv _).symm
  have ht' : tlW s (rebr v v' hv) = rebr (Word.whiskerL s v) (Word.whiskerL s v') (braids_whiskerL s hv) :=
    (rebr_whiskerL s v v' hv _).symm
  have e := icW'_natural_right_rebrConj (pre := pre) (u := u) (η := rebr v v' hv) (post := post) (A := A)
    (M := pre.comp ((icTgt u v).comp post)) (M' := pre.comp ((icSrc u v').comp post)) (C := C) h₁ rfl
    (braids_natR_tgt pre u post v) ((braids_natR_tgt pre u post v').symm.trans k₂) (braids_natR_src pre u post v').symm rfl
  rw [ht, ht'] at e
  simp only [ctxIso_rebr, rebrConj_rebr, rebrConj_trans_rebr, rebr_trans_rebrConj] at e
  exact e

/-- **The transported interchange depends on the left block only through its braids** (`icW'_natural_left_rebrConj` at `rebr u u'`). -/
theorem rebrConj_icW'_congr_left (pre : Word a (s.tensor t)) {u u' : Word s s'} (hu : u.braids = u'.braids) (v : Word t t')
    (post : Word (s'.tensor t') b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = C.braids)
    (k₁ : A.braids = (pre.comp ((icSrc u' v).comp post)).braids) (k₂ : (pre.comp ((icTgt u' v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' u v) post) h₁ h₂ = rebrConj A C (ctxIso pre (icW' u' v) post) k₁ k₂ := by
  have ht : trW (rebr u u' hu) t' = rebr (Word.whiskerR u t') (Word.whiskerR u' t') (braids_whiskerR hu t') :=
    (rebr_whiskerR u u' t' hu _).symm
  have ht' : trW (rebr u u' hu) t = rebr (Word.whiskerR u t) (Word.whiskerR u' t) (braids_whiskerR hu t) :=
    (rebr_whiskerR u u' t hu _).symm
  have e := icW'_natural_left_rebrConj pre (rebr u u' hu) v post (A := A) (M := pre.comp ((icSrc u' v).comp post))
    (M' := pre.comp ((icTgt u v).comp post)) (C := C) (h₁.trans (braids_nat_tgt pre v post u))
    (braids_nat_tgt pre v post u').symm rfl k₂ rfl (braids_nat_src pre v post u)
  rw [ht, ht'] at e
  simp only [ctxIso_rebr, rebrConj_rebr, rebrConj_trans_rebr, rebr_trans_rebrConj] at e
  exact e.symm

end Congr

section Free

variable {a b s s' t t' : Obj B}

/-- **A braid-free prefix of the left block moves into the context**: `icW' (A₀ ⊙ u) v` in `(pre, post)` is `icW' u v` in
`(pre ⊙ (A₀ ▷ t), post)` (`icW'_split_left_rebrConj`, the first piece bookkeeping by `rebrConj_icW'_braidfree`). -/
theorem rebrConj_icW'_pre_free {s₀ : Obj B} (pre : Word a (s₀.tensor t)) (A₀ : Word s₀ s) (u : Word s s') (v : Word t t')
    (post : Word (s'.tensor t') b) (hA : A₀.braids = []) (hc : (icSrc A₀ v).braids = (icTgt A₀ v).braids) {X Y : Word a b}
    (h₁ : X.braids = (pre.comp ((icSrc (A₀.comp u) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (A₀.comp u) v).comp post)).braids = Y.braids) :
    rebrConj X Y (ctxIso pre (icW' (A₀.comp u) v) post) h₁ h₂ =
      rebrConj X Y (ctxIso (pre.comp (Word.whiskerR A₀ t)) (icW' u v) post)
        (h₁.trans ((braids_icTgt₂ pre A₀ u v post).symm.trans ((braids_compL pre (braids_compR hc ((Word.whiskerR u t').comp post))).trans
          (braids_icTgt₁ pre A₀ u v post).symm)))
        ((braids_icSrc₁ pre A₀ u v post).symm.trans h₂) := by
  rw [icW'_split_left_rebrConj pre A₀ u v post h₁ h₂ (M := icSrc₂ pre A₀ u v post) rfl (braids_icTgt₁ pre A₀ u v post).symm,
    rebrConj_icW'_braidfree pre A₀ v ((Word.whiskerR u t').comp post) hA hc, rebr_trans_rebrConj]

/-- **A braid-free suffix of the left block moves into the context**: `icW' (u ⊙ A') v` in `(pre, post)` is `icW' u v` in
`(pre, (A' ▷ t') ⊙ post)`. -/
theorem rebrConj_icW'_post_free {s'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (A' : Word s' s'') (v : Word t t')
    (post : Word (s''.tensor t') b) (hA : A'.braids = []) (hc : (icSrc A' v).braids = (icTgt A' v).braids) {X Y : Word a b}
    (h₁ : X.braids = (pre.comp ((icSrc (u.comp A') v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (u.comp A') v).comp post)).braids = Y.braids) :
    rebrConj X Y (ctxIso pre (icW' (u.comp A') v) post) h₁ h₂ =
      rebrConj X Y (ctxIso pre (icW' u v) ((Word.whiskerR A' t').comp post)) (h₁.trans (braids_icTgt₂ pre u A' v post).symm)
        ((braids_icTgt₁ pre u A' v post).symm.trans ((braids_compL (pre.comp (Word.whiskerR u t)) (braids_compR hc post)).trans
          ((braids_icSrc₁ pre u A' v post).symm.trans h₂))) := by
  rw [icW'_split_left_rebrConj pre u A' v post h₁ h₂ (M := icSrc₂ pre u A' v post) rfl (braids_icTgt₁ pre u A' v post).symm,
    rebrConj_icW'_braidfree (pre.comp (Word.whiskerR u t)) A' v post hA hc, rebrConj_trans_rebr]

/-- **A braid-free prefix of the right block moves into the context**: `icW' u (C ⊙ v)` in `(pre, post)` is `icW' u v` in
`(pre ⊙ (s ◁ C), post)` (`icW'_comp_right_rebrConj`, the piece at `C` bookkeeping by `rebrConj_icW'_braidfree_right`). -/
theorem rebrConj_icW'_pre_free_right {t₀ : Obj B} (pre : Word a (s.tensor t₀)) (u : Word s s') (C : Word t₀ t) (v : Word t t')
    (post : Word (s'.tensor t') b) (hC : C.braids = []) (hc : (icSrc u C).braids = (icTgt u C).braids) {X Y : Word a b}
    (h₁ : X.braids = (pre.comp ((icSrc u (C.comp v)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt u (C.comp v)).comp post)).braids = Y.braids) :
    rebrConj X Y (ctxIso pre (icW' u (C.comp v)) post) h₁ h₂ =
      rebrConj X Y (ctxIso (pre.comp (Word.whiskerL s C)) (icW' u v) post) (h₁.trans (braids_icSrcR₁ pre u C v post))
        ((braids_icTgtR₁ pre u C v post).trans ((braids_compL pre (braids_compR hc ((Word.whiskerL s' v).comp post))).trans
          ((braids_icTgtR₂ pre u C v post).trans h₂))) := by
  rw [icW'_comp_right_rebrConj pre u C v post h₁ h₂ (M := icTgtR₁ pre u C v post) rfl (braids_icTgtR₁ pre u C v post),
    rebrConj_icW'_braidfree_right pre u C ((Word.whiskerL s' v).comp post) hC hc, rebrConj_trans_rebr]

/-- **A braid-free suffix of the right block moves into the context**: `icW' u (v ⊙ C')` in `(pre, post)` is `icW' u v` in
`(pre, (s' ◁ C') ⊙ post)`. -/
theorem rebrConj_icW'_post_free_right {t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v : Word t t') (C' : Word t' t'')
    (post : Word (s'.tensor t'') b) (hC : C'.braids = []) (hc : (icSrc u C').braids = (icTgt u C').braids) {X Y : Word a b}
    (h₁ : X.braids = (pre.comp ((icSrc u (v.comp C')).comp post)).braids)
    (h₂ : (pre.comp ((icTgt u (v.comp C')).comp post)).braids = Y.braids) :
    rebrConj X Y (ctxIso pre (icW' u (v.comp C')) post) h₁ h₂ =
      rebrConj X Y (ctxIso pre (icW' u v) ((Word.whiskerL s' C').comp post))
        (h₁.trans ((braids_icSrcR₁ pre u v C' post).trans ((braids_compL (pre.comp (Word.whiskerL s v)) (braids_compR hc post)).trans
          (braids_icTgtR₁ pre u v C' post))))
        ((braids_icTgtR₂ pre u v C' post).trans h₂) := by
  rw [icW'_comp_right_rebrConj pre u v C' post h₁ h₂ (M := icTgtR₁ pre u v C' post) rfl (braids_icTgtR₁ pre u v C' post),
    rebrConj_icW'_braidfree_right (pre.comp (Word.whiskerL s v)) u C' post hC hc, rebr_trans_rebrConj]

end Free

section Rest

variable {a b s s' t t' : Obj B}

/-- **An inert rest on the left of both blocks is a left whisker of the interchange**, `icW'` direction (`icW_rest_left` read
backwards): `icW' (Q ◁ u) v` is `U_Q ⊗ icW' u v` between `a_{Q,s,t}` and `a•_{Q,s',t'}`. -/
theorem icW'_rest_left (Q : Obj B) (u : Word s s') (v : Word t t')
    (h₁ : (icTgt (Word.whiskerL Q u) v).braids =
      ((Word.assoc Q s t).comp ((Word.whiskerL Q (icTgt u v)).comp (Word.assocInv Q s' t'))).braids)
    (h₂ : ((Word.assoc Q s t).comp ((Word.whiskerL Q (icSrc u v)).comp (Word.assocInv Q s' t'))).braids =
      (icSrc (Word.whiskerL Q u) v).braids) :
    icW' (Word.whiskerL Q u) v =
      rebrConj (icSrc (Word.whiskerL Q u) v) (icTgt (Word.whiskerL Q u) v)
        (ctxIso (Word.assoc Q s t) (tlW Q (icW' u v)) (Word.assocInv Q s' t')) h₂.symm h₁.symm := by
  have h := congrArg Iso.symm (icW_rest_left Q u v h₁ h₂)
  simp only [rebrConj_symm, ctxIso_symm, tlW_symm, icW_symm] at h
  exact h

/-- `icW'_rest_left` in a `rebrConj` context: the inert rest `Q` leaves the blocks, the associators join the context. -/
theorem rebrConj_icW'_rest_left (Q : Obj B) (pre : Word a ((Q.tensor s).tensor t)) (u : Word s s') (v : Word t t')
    (post : Word ((Q.tensor s').tensor t') b)
    (h₁' : (icTgt (Word.whiskerL Q u) v).braids =
      ((Word.assoc Q s t).comp ((Word.whiskerL Q (icTgt u v)).comp (Word.assocInv Q s' t'))).braids)
    (h₂' : ((Word.assoc Q s t).comp ((Word.whiskerL Q (icSrc u v)).comp (Word.assocInv Q s' t'))).braids =
      (icSrc (Word.whiskerL Q u) v).braids) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (Word.whiskerL Q u) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL Q u) v).comp post)).braids = C.braids)
    (k₁ : A.braids = ((pre.comp (Word.assoc Q s t)).comp ((Word.whiskerL Q (icSrc u v)).comp ((Word.assocInv Q s' t').comp post))).braids)
    (k₂ : ((pre.comp (Word.assoc Q s t)).comp ((Word.whiskerL Q (icTgt u v)).comp ((Word.assocInv Q s' t').comp post))).braids =
      C.braids) :
    rebrConj A C (ctxIso pre (icW' (Word.whiskerL Q u) v) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.assoc Q s t)) (tlW Q (icW' u v)) ((Word.assocInv Q s' t').comp post)) k₁ k₂ := by
  rw [icW'_rest_left Q u v h₁' h₂', ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

end Rest

section Under

variable {a b : Obj B}

/-- **An identity of transported atoms holds under `U_{P₀} ⊗ −`**: from `E : rebrConj S T (ctxIso pre η post) = rebrConj S T (ctxIso pre' η' post')`
follows the same for `tlW P₀ η`, `tlW P₀ η'` in the whiskered contexts inside any outer context `(A', D'')`
(`rebrConj_tlW`, `tlW_ctx_eq`, `rebrConj_ctx_nest`, `rebrConj_transport_congr`). -/
theorem rebrConj_tlW_under (P₀ : Obj B) {a₀ b₀ m n m' n' : Obj B} {ws wt : Word m n} {ws' wt' : Word m' n'} {η : ws.eval ≅ wt.eval}
    {η' : ws'.eval ≅ wt'.eval} {pre : Word a₀ m} {pre' : Word a₀ m'} {post : Word n b₀} {post' : Word n' b₀} {S T : Word a₀ b₀}
    {p : S.braids = (pre.comp (ws.comp post)).braids} {q : (pre.comp (wt.comp post)).braids = T.braids}
    {p' : S.braids = (pre'.comp (ws'.comp post')).braids} {q' : (pre'.comp (wt'.comp post')).braids = T.braids}
    (E : rebrConj S T (ctxIso pre η post) p q = rebrConj S T (ctxIso pre' η' post') p' q')
    (A' : Word a (P₀.tensor a₀)) (D'' : Word (P₀.tensor b₀) b) {x y : Word a b}
    (h₁ : x.braids = ((A'.comp (Word.whiskerL P₀ pre)).comp ((Word.whiskerL P₀ ws).comp ((Word.whiskerL P₀ post).comp D''))).braids)
    (h₂ : ((A'.comp (Word.whiskerL P₀ pre)).comp ((Word.whiskerL P₀ wt).comp ((Word.whiskerL P₀ post).comp D''))).braids = y.braids)
    (k₁ : x.braids = ((A'.comp (Word.whiskerL P₀ pre')).comp ((Word.whiskerL P₀ ws').comp ((Word.whiskerL P₀ post').comp D''))).braids)
    (k₂ : ((A'.comp (Word.whiskerL P₀ pre')).comp ((Word.whiskerL P₀ wt').comp ((Word.whiskerL P₀ post').comp D''))).braids = y.braids) :
    rebrConj x y (ctxIso (A'.comp (Word.whiskerL P₀ pre)) (tlW P₀ η) ((Word.whiskerL P₀ post).comp D'')) h₁ h₂ =
      rebrConj x y (ctxIso (A'.comp (Word.whiskerL P₀ pre')) (tlW P₀ η') ((Word.whiskerL P₀ post').comp D'')) k₁ k₂ := by
  have e' := congrArg (fun θ => ctxIso A' (tlW P₀ θ) D'') E
  simp only [rebrConj_tlW, tlW_ctx_eq, rebrConj_conj, ctxIso_rebrConj, rebrConj_ctx_nest] at e'
  exact rebrConj_transport_congr _ _ _ _ e' h₁ h₂

end Under

end BraidedMonoidalBicategory

end Cattrace
