import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssocStacked

/-!
# Interchange laws for the LEFT block in the `icW'` direction (XiIcLeftTools)

The landed interchange laws are stated for `icW u v = (blockInterchange u.eval v.eval).symm : icTgt u v ≅ icSrc u v` (the block `u`
moves to the back): `icW_comp_left_rebrConj`, `icW_natural_left_rebrConj` (XiNormalForm), `icW_shift_inert` (IcBlockShift),
`icW_braidfree_eq_rebr` (XiKillTools). The generated chains of the Reorder parts (`XiCoreL_Cores`, `XiCoreL_ReorderParts_*`) and the
TenZ left-block laws carry the other direction, `icW' u v = blockInterchange u.eval v.eval : icSrc u v ≅ icTgt u v` (the block `v`
moves right past the block `u`). This module reads the landed laws for `icW'`, each derived by `congrArg Iso.symm` from its landed
twin (`icW_symm`, `rebrConj_symm`, `ctxIso_symm`, `trW_symm`, `Iso.trans_symm`), and adds the bookkeeping forms they are used with:

* `rebrConj_rebr`: a transported bookkeeping cell is bookkeeping;
* `icW'_split_left_rebrConj`: `icW' (u₁ ⊙ u₂) v` in a context is `icW' u₁ v` then `icW' u₂ v`, each in its context;
* `icW'_natural_left_rebrConj`: a cell `ζ` on the left block slides from after `icW' w' v` to before `icW' w v` (passive-strand
  attribution of the left block under rebracketing);
* `icW'_braidfree_eq_rebr`, `rebrConj_icW'_braidfree`: the interchange of a braid-free left block is bookkeeping, alone and transported;
* `icW'_shift_inert`, `rebrConj_icW'_shift_inert`: an inert strand `Q` at the right end of the left block moves into the right block
  across the associators, alone and transported;
* `rebrConj_transport_congr`, `braids_tl_tr_under`, `rebrConj_tl_tr_swap_under`: the C7 swap `(U_P ⊗ η) ⊗ U_Q ↦ U_P ⊗ (η ⊗ U_Q)` of
  `MergeAssocStacked.rebrConj_tl_tr_swap` under a further `U_{P₀} ⊗ −`, with the transport-independence lemma it needs
  (`XiCoreK2bSlot`'s private `xcK2b_slot_transport_congr` / `xcK2b_slot_tltr_tlP`, stated once and publicly).

Provenance: G2 worker aed0, 2026-10-27, written for `xL_reorderParts_AZ` (region AZ of the `XiCoreL` reorder, `XiCoreL_ReorderParts_AZ`),
used by the other Reorder parts (ad64's (R) bridges) and the TenZ left-block laws (acfe, D1.5). No `sorry`; axioms: the standard three,
and `sorryAx` only through `rebr` (the bookkeeping node `lem_3_fold_braid_compat_assoc_bookkeeping`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Bookkeeping

variable {s t : Obj B}

/-- A transported bookkeeping cell is bookkeeping. -/
theorem rebrConj_rebr {a b w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) :
    rebrConj a b (rebr w₁ w₂ h) h₁ h₂ = rebr a b (h₁.trans (h.trans h₂)) := by
  rw [rebrConj, rebr_trans, rebr_trans]

end Bookkeeping

section Primed

variable {a b s s' t t' : Obj B}

/-- **The interchange `icW'` at a composite left block is the two interchanges in their contexts**
(`icW_comp_left_rebrConj` read backwards): `v` right past `u₁ ⊙ u₂` is `v` right past `u₁`, then right past `u₂`. The same law
with the braids hypotheses in the opposite orientation is XiExcursionLaw's `icW'_comp_left_rebrConj` (`Cattrace.TwoDualizableData`, G3). -/
theorem icW'_split_left_rebrConj {s'' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
    (post : Word (s''.tensor t') b) {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids = C.braids)
    (k₂ : (icSrc₂ pre u₁ u₂ v post).braids = M.braids) (k₃ : M.braids = (icTgt₁ pre u₁ u₂ v post).braids) :
    rebrConj A C (ctxIso pre (icW' (u₁.comp u₂) v) post) h₁ h₂ =
      rebrConj A M (ctxIso pre (icW' u₁ v) ((Word.whiskerR u₂ t').comp post)) (h₁.trans (braids_icTgt₂ pre u₁ u₂ v post).symm) k₂ ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post) k₃ ((braids_icSrc₁ pre u₁ u₂ v post).symm.trans h₂) := by
  have h := congrArg Iso.symm (icW_comp_left_rebrConj pre u₁ u₂ v post (A := C) (M := M) (C := A) h₂.symm h₁.symm k₃.symm k₂.symm)
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, icW_symm] at h
  exact h

/-- **The interchange `icW'` is natural in its left block, in context** (`icW_natural_left_rebrConj` read backwards): a cell `ζ` on
the left block before the interchange (the block in second place) is the cell after it (the block in first place). -/
theorem icW'_natural_left_rebrConj (pre : Word a (s.tensor t)) {w w' : Word s s'} (ζ : w.eval ≅ w'.eval) (v : Word t t')
    (post : Word (s'.tensor t') b) {A M M' C : Word a b}
    (h₁ : A.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w' t').comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((icSrc w' v).comp post)).braids)
    (h₄ : (pre.comp ((icTgt w' v).comp post)).braids = C.braids)
    (k₂ : (pre.comp ((icTgt w v).comp post)).braids = M'.braids)
    (k₃ : M'.braids = (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post))).braids) :
    rebrConj A M (ctxIso (pre.comp (Word.whiskerL s v)) (trW ζ t') post) h₁ h₂ ≪≫
        rebrConj M C (ctxIso pre (icW' w' v) post) h₃ h₄ =
      rebrConj A M' (ctxIso pre (icW' w v) post) (h₁.trans (braids_nat_tgt pre v post w).symm) k₂ ≪≫
        rebrConj M' C (ctxIso pre (trW ζ t) ((Word.whiskerL s' v).comp post)) k₃ ((braids_nat_src pre v post w').symm.trans h₄) := by
  have h := congrArg Iso.symm (icW_natural_left_rebrConj pre (η := ζ.symm) v post (A := C) (M := M) (M' := M') (C := A)
    h₄.symm h₃.symm h₂.symm h₁.symm k₃.symm k₂.symm)
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, icW_symm, trW_symm, Iso.symm_symm_eq] at h
  exact h

/-- **The interchange `icW'` at a braid-free left block is bookkeeping** (`icW_braidfree_eq_rebr` read backwards). -/
theorem icW'_braidfree_eq_rebr (w : Word s s') (v : Word t t') (hw : w.braids = []) (h : (icSrc w v).braids = (icTgt w v).braids) :
    icW' w v = rebr (icSrc w v) (icTgt w v) h := by
  rw [rebr_eq_cell (Cell.symm (Cell.interchange w v (Or.inl hw))) h]; rfl

/-- The same in a `rebrConj` context: the factor is a `rebr` between its stations. -/
theorem rebrConj_icW'_braidfree (pre : Word a (s.tensor t)) (w : Word s s') (v : Word t t') (post : Word (s'.tensor t') b)
    (hw : w.braids = []) (h : (icSrc w v).braids = (icTgt w v).braids) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc w v).comp post)).braids) (h₂ : (pre.comp ((icTgt w v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' w v) post) h₁ h₂ = rebr A C (h₁.trans ((braids_compL pre (braids_compR h post)).trans h₂)) := by
  rw [icW'_braidfree_eq_rebr w v hw h, ctxIso_rebr, rebrConj_rebr]

/-- **An inert strand between the blocks belongs to either block**, `icW'` direction (`icW_shift_inert` read backwards). -/
theorem icW'_shift_inert (u : Word s s') (Q : Obj B) (v : Word t t')
    (h₁ : (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids)
    (h₂ : ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids) :
    icW' (Word.whiskerR u Q) v =
      rebrConj (icSrc (Word.whiskerR u Q) v) (icTgt (Word.whiskerR u Q) v)
        (ctxIso (Word.assoc s Q t) (icW' u (Word.whiskerL Q v)) (Word.assocInv s' Q t')) h₂.symm h₁.symm := by
  have h := congrArg Iso.symm (icW_shift_inert u Q v h₁ h₂)
  simp only [rebrConj_symm, ctxIso_symm, icW_symm] at h
  exact h

/-- `icW'_shift_inert` in a `rebrConj` context: the block split moved across the associators, the inert strand `Q` joining the
right block. -/
theorem rebrConj_icW'_shift_inert (Q : Obj B) (pre : Word a ((s.tensor Q).tensor t)) (u : Word s s') (v : Word t t')
    (post : Word ((s'.tensor Q).tensor t') b)
    (h₁' : (icTgt (Word.whiskerR u Q) v).braids =
      ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids)
    (h₂' : ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids =
      (icSrc (Word.whiskerR u Q) v).braids) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (Word.whiskerR u Q) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerR u Q) v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' (Word.whiskerR u Q) v) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.assoc s Q t)) (icW' u (Word.whiskerL Q v)) ((Word.assocInv s' Q t').comp post))
        ((h₁.trans (braids_compL pre (braids_compR h₂'.symm post))).trans (braids_nest pre (Word.assoc s Q t) _ (Word.assocInv s' Q t') post))
        ((braids_nest pre (Word.assoc s Q t) _ (Word.assocInv s' Q t') post).symm.trans
          ((braids_compL pre (braids_compR h₁'.symm post)).trans h₂)) := by
  rw [icW'_shift_inert u Q v h₁' h₂', ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

end Primed

section Swap

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- Transport along two different bookkeeping stations is the same (`rebrConj_eq_rebrConj_rebrConj`, `rebrConj_conj`): an identity of
transported atoms between fixed stations `S`, `T` holds between any stations with the same braids (K2b's `xcK2b_slot_transport_congr`). -/
theorem rebrConj_transport_congr {s t : Obj B} {S T s₁ t₁ s₂ t₂ : Word s t} {θ₁ : s₁.eval ≅ t₁.eval} {θ₂ : s₂.eval ≅ t₂.eval}
    (p : S.braids = s₁.braids) (q : t₁.braids = T.braids) (p' : S.braids = s₂.braids) (q' : t₂.braids = T.braids)
    (E : rebrConj S T θ₁ p q = rebrConj S T θ₂ p' q') {x y : Word s t} (h₁ : x.braids = s₁.braids) (h₂ : t₁.braids = y.braids) :
    rebrConj x y θ₁ h₁ h₂ = rebrConj x y θ₂ (h₁.trans (p.symm.trans p')) (q'.trans (q.symm.trans h₂)) := by
  rw [rebrConj_eq_rebrConj_rebrConj θ₁ S T p q, E, rebrConj_conj]

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
theorem braids_tl_tr_under (P₀ P Q : Obj B) {a₀ b₀ a b : Obj B} (A' : Word a (P₀.tensor a₀)) (A : Word a₀ ((P.tensor m).tensor Q))
    (w : Word m n) (D' : Word (P.tensor (n.tensor Q)) b₀) (D'' : Word (P₀.tensor b₀) b) :
    ((A'.comp (Word.whiskerL P₀ A)).comp ((Word.whiskerL P₀ (Word.whiskerR (Word.whiskerL P w) Q)).comp
        ((Word.whiskerL P₀ ((Word.assoc P n Q).comp D')).comp D''))).braids =
      ((A'.comp (Word.whiskerL P₀ (A.comp (Word.assoc P m Q)))).comp ((Word.whiskerL P₀ (Word.whiskerL P (Word.whiskerR w Q))).comp
        ((Word.whiskerL P₀ D').comp D''))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]

/-- (C7 under `U_{P₀} ⊗ −`) `U_{P₀} ⊗ ((U_P ⊗ η) ⊗ U_Q)` in a context is `U_{P₀} ⊗ (U_P ⊗ (η ⊗ U_Q))` in the context moved across the
associator under `P₀` (`rebrConj_tl_tr_swap` lifted by `tlW P₀`; K2b's `xcK2b_slot_tltr_tlP`). -/
theorem rebrConj_tl_tr_swap_under (P₀ P Q : Obj B) {a₀ b₀ a b : Obj B}
    (A' : Word a (P₀.tensor a₀)) (A : Word a₀ ((P.tensor m).tensor Q)) (D' : Word (P.tensor (n.tensor Q)) b₀) (D'' : Word (P₀.tensor b₀) b)
    {x y : Word a b}
    (h₁ : x.braids = ((A'.comp (Word.whiskerL P₀ A)).comp ((Word.whiskerL P₀ (Word.whiskerR (Word.whiskerL P ws) Q)).comp
        ((Word.whiskerL P₀ ((Word.assoc P n Q).comp D')).comp D''))).braids)
    (h₂ : ((A'.comp (Word.whiskerL P₀ A)).comp ((Word.whiskerL P₀ (Word.whiskerR (Word.whiskerL P wt) Q)).comp
        ((Word.whiskerL P₀ ((Word.assoc P n Q).comp D')).comp D''))).braids = y.braids) :
    rebrConj x y (ctxIso (A'.comp (Word.whiskerL P₀ A)) (tlW P₀ (trW (tlW P η) Q)) ((Word.whiskerL P₀ ((Word.assoc P n Q).comp D')).comp D'')) h₁ h₂ =
      rebrConj x y (ctxIso (A'.comp (Word.whiskerL P₀ (A.comp (Word.assoc P m Q)))) (tlW P₀ (tlW P (trW η Q))) ((Word.whiskerL P₀ D').comp D''))
        (h₁.trans (braids_tl_tr_under P₀ P Q A' A ws D' D'')) ((braids_tl_tr_under P₀ P Q A' A wt D' D'').symm.trans h₂) := by
  have e := rebrConj_tl_tr_swap P Q A D' (η := η)
    (x := A.comp ((Word.whiskerR (Word.whiskerL P ws) Q).comp ((Word.assoc P n Q).comp D')))
    (y := A.comp ((Word.whiskerR (Word.whiskerL P wt) Q).comp ((Word.assoc P n Q).comp D'))) (id rfl) (id rfl)
  rw [rebrConj_self] at e
  have e' := congrArg (fun t => ctxIso A' (tlW P₀ t) D'') e
  simp only [rebrConj_tlW, tlW_ctx_eq, rebrConj_conj, ctxIso_rebrConj, rebrConj_ctx_nest] at e'
  exact rebrConj_transport_congr _ _ _ _ e' h₁ h₂

end Swap

end BraidedMonoidalBicategory

end Cattrace
