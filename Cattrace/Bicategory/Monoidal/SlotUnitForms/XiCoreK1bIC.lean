import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bNF
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiLiftTools

/-! # The six generator interchanges of the K1b slot link in canonical form (`xcK1bIC_eta9` … `xcK1bIC_eta14`)

FROZEN statement file (G3 worker a36fb, 2026-10-27 06:30Z; N6 of `k1b_plan.md`, assigned by the G3 lead to a G4 hand).
Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bIC`, prefix `xcK1bIC_`. Six `sorry`s; landed imports only.

## What it is for

a9fa's normal form `xcK1b_cmp1A1_nf` (XiCoreK1bNF) writes the six interchange atoms η₉ … η₁₄ of `g1rCmp1A1` as `icW' u v` with
the generator's block words (`gr1p…`: a braid letter with associators and inert strands inside each block). The slot link
`xcK1b_slotLink` has the same interchanges as single-letter cells `icW' (braid X₃ X_x) (…braid X₄ X_y…)` under whiskers
(ρ₁₁, ρ₁₂, ρ₁₃), and the shuffle's interchange ι decomposes into such cells too. Each lemma here rewrites one generator
interchange into its canonical cell: `icW' u v = rebrConj (icSrc u v) (icTgt u v) (ctxIso a C c) _ _` with `a`, `c` the
associator words between the generator's bracketing and the canonical one. Strands 3 4 5 6 7 8 9 10 = `A A* A A* A A* A* A`
(`A* = d.dual`), `T = X₉ ⊗ X₁₀`, `R = X₈ ⊗ T`; the braid letters: `b₃₅ = braid X₃ X₅`, `b₄₈ = braid X₄ X₈`, ….

## Route (all tools landed)

1. Split the composite blocks into single-letter interchanges: left block `u₁ ⊙ u₂` by `icW_comp_left_rebrConj`
   (XiNormalForm l.837) read through `icW_symm`/`icW'_symm` (the atoms are `icW'`), right block `v₁ ⊙ v₂` by
   `icW'_comp_right_rebrConj` (XiKillTools l.94).
2. Kill the associator interchanges: a braid-free block makes the interchange bookkeeping — `icW_braidfree_eq_rebr`
   (XiKillTools l.340, left block) and `xcK1bIC_icW'_braidfree_right` below (right block, `Cell.interchange … (Or.inr _)`).
3. Move the inert strands out of the blocks: `icW_rest_right u v R` (a trailing `▷ R` of the right block becomes `trW · R`),
   `icW_rest_left Q u v` (a leading `Q ◁` of the left block becomes `tlW Q ·`), `icW_shift_inert u Q v` (an inert `Q` between
   the blocks, `(u ▷ Q)`, moves into the right block as `Q ◁ v`) — all IcBlockShift, stated for `icW`; read through `icW'_symm`.
4. The contexts: `rebrConj_ctx_nest`, `rebrConj_conj`, `tlW_ctx_eq`, `trW_ctx_eq` collect the associators into `a`, `c`;
   any braid-free words with the right endpoints are accepted by `rebrConj_ctx` (MergeAssoc l.474). Parts ≤ 40 s. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- The interchange at a braid-free RIGHT block is bookkeeping (`Cell.interchange`, right case; the mirror of
`icW_braidfree_eq_rebr`). -/
theorem xcK1bIC_icW_braidfree_right {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hv : v.braids = [])
    (h : (icTgt u v).braids = (icSrc u v).braids) : icW u v = rebr (icTgt u v) (icSrc u v) h := by
  rw [rebr_eq_cell (Cell.interchange u v (Or.inr hv)) h]; rfl

/-- The same for the inverse interchange `icW'`. -/
theorem xcK1bIC_icW'_braidfree_right {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (hv : v.braids = [])
    (h : (icSrc u v).braids = (icTgt u v).braids) : icW' u v = rebr (icSrc u v) (icTgt u v) h := by
  rw [← icW_symm, xcK1bIC_icW_braidfree_right u v hv h.symm, rebr_symm]

/-! ### Tools of the six proofs (G4 hand, prefix `xcK1bIC_`)

Each proof puts the generator's `icW' u v` into the empty context (`xcK1bIC_pad`), peels the braid-free letters off the two
blocks one at a time (`xcK1bIC_killL₁`/`killL₂`: the first/last letter of the left block, `xcK1bIC_killR₁`/`killR₂`: of the right
block — the split `icW_comp_left_rebrConj` read through `icW_symm`, or `icW'_comp_right_rebrConj`, whose braid-free factor is
bookkeeping by `icW_braidfree_eq_rebr` / `Cell.interchange` and merges into the neighbouring `rebr`), moves the inert strands out
by the `icW'` forms of IcBlockShift's laws (`xcK1bIC_rest_right'`, `xcK1bIC_rest_left'`, `xcK1bIC_shift_inert'`), normalises the
nested contexts (`rebrConj_trW`, `trW_ctx_eq`, `rebrConj_tlW`, `tlW_ctx_eq`, `ctxIso_rebrConj`, `rebrConj_conj`,
`rebrConj_ctx_nest`; for η14 also `xcK1bIC_tl_tl_trW`, C8' under `_ ⊗ U_T`) and changes the braid-free contexts to the stated
associator words (`rebrConj_ctx`). The braid-free side conditions of the kills are auto-discharged (`autoParam`). -/

/-- The braid lists of two braid-free contexts (or of two stations), compared. -/
macro "xcK1bIC_braids" : tactic =>
  `(tactic| simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

section Tools

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {a b s m s' t t₁ t' : Obj B}

/-- A bare interchange is itself in the empty context. -/
theorem xcK1bIC_pad (u : Word s s') (v : Word t t') :
    icW' u v = rebrConj (icSrc u v) (icTgt u v) (ctxIso (Word.id (s.tensor t)) (icW' u v) (Word.id (s'.tensor t')))
      (braids_bare_pad _) (braids_bare_pad _).symm :=
  (rebrConj_self (icW' u v)).symm.trans (rebrConj_bare_pad (icW' u v) (id rfl) (id rfl))

/-- The two words of an interchange at a braid-free left block have the same braids. -/
theorem xcK1bIC_br_free_left (w : Word s s') (v : Word t t') (hw : ∀ p : List B, w.braidsAux p = []) (hs : s.strands = s'.strands) :
    (icSrc w v).braids = (icTgt w v).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hw, hs]

/-- The two words of an interchange at a braid-free right block have the same braids. -/
theorem xcK1bIC_br_free_right (u : Word s s') (v : Word t t') (hw : ∀ p : List B, v.braidsAux p = []) :
    (icSrc u v).braids = (icTgt u v).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hw]

/-- The interchange at a braid-free left block is bookkeeping, `icW'` form (`icW_braidfree_eq_rebr`). -/
theorem xcK1bIC_icW'_free_left (w : Word s s') (v : Word t t') (hw : ∀ p : List B, w.braidsAux p = []) (hs : s.strands = s'.strands) :
    icW' w v = rebr (icSrc w v) (icTgt w v) (xcK1bIC_br_free_left w v hw hs) := by
  rw [← icW_symm, icW_braidfree_eq_rebr _ _ (hw []) (xcK1bIC_br_free_left w v hw hs).symm, rebr_symm]

/-- The interchange at a braid-free right block is bookkeeping, `icW'` form (`Cell.interchange`, right case). -/
theorem xcK1bIC_icW'_free_right (u : Word s s') (v : Word t t') (hw : ∀ p : List B, v.braidsAux p = []) :
    icW' u v = rebr (icSrc u v) (icTgt u v) (xcK1bIC_br_free_right u v hw) := by
  have h : icW u v = rebr (icTgt u v) (icSrc u v) (xcK1bIC_br_free_right u v hw).symm := by
    rw [rebr_eq_cell (Cell.interchange u v (Or.inr (hw [])))]; rfl
  rw [← icW_symm, h, rebr_symm]

section Kill

variable (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b)

theorem xcK1bIC_brL₁ (u₁ : Word s m) (u₂ : Word m s') (v : Word t t') (hw : ∀ p : List B, u₁.braidsAux p = [])
    (hs : s.strands = m.strands) :
    (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids = ((pre.comp (Word.whiskerR u₁ t)).comp ((icSrc u₂ v).comp post)).braids := by
  simp only [icSrc, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hw, hs]

theorem xcK1bIC_brL₂ (u₁ : Word s m) (u₂ : Word m s') (v : Word t t') (hw : ∀ p : List B, u₂.braidsAux p = [])
    (hs : m.strands = s'.strands) :
    (pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids = (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids := by
  simp only [icTgt, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hw, hs]

theorem xcK1bIC_brR₁ (u : Word s s') (v₁ : Word t t₁) (v₂ : Word t₁ t') (hw : ∀ p : List B, v₁.braidsAux p = []) :
    ((pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)).braids = (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids := by
  simp only [icTgt, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hw]

theorem xcK1bIC_brR₂ (u : Word s s') (v₁ : Word t t₁) (v₂ : Word t₁ t') (hw : ∀ p : List B, v₂.braidsAux p = []) :
    (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids = (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids := by
  simp only [icSrc, Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil, hw]

/-- **A braid-free first letter of the left block leaves it as context** (the split `icW_comp_left_rebrConj` through `icW_symm`,
its braid-free factor absorbed). -/
theorem xcK1bIC_killL₁ (u₁ : Word s m) (u₂ : Word m s') (v : Word t t') {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids = C.braids)
    (hw : ∀ p : List B, u₁.braidsAux p = [] := by intro p; simp only [Word.braidsAux])
    (hs : s.strands = m.strands := by first | rfl | simp only [Obj.strands, List.append_assoc, List.cons_append, List.nil_append]) :
    rebrConj A C (ctxIso pre (icW' (u₁.comp u₂) v) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post) (h₁.trans (xcK1bIC_brL₁ pre post u₁ u₂ v hw hs))
        ((braids_icSrc₁ pre u₁ u₂ v post).symm.trans h₂) := by
  have e := congrArg Iso.symm (icW_comp_left_rebrConj pre u₁ u₂ v post (A := C) (C := A) (M := icSrc₂ pre u₁ u₂ v post)
    h₂.symm h₁.symm (braids_icTgt₁ pre u₁ u₂ v post) rfl)
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, icW_symm] at e
  rw [e, xcK1bIC_icW'_free_left u₁ v hw hs, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebr_trans_rebrConj]

/-- **A braid-free last letter of the left block leaves it as context.** -/
theorem xcK1bIC_killL₂ (u₁ : Word s m) (u₂ : Word m s') (v : Word t t') {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids = C.braids)
    (hw : ∀ p : List B, u₂.braidsAux p = [] := by intro p; simp only [Word.braidsAux])
    (hs : m.strands = s'.strands := by first | rfl | simp only [Obj.strands, List.append_assoc, List.cons_append, List.nil_append]) :
    rebrConj A C (ctxIso pre (icW' (u₁.comp u₂) v) post) h₁ h₂ =
      rebrConj A C (ctxIso pre (icW' u₁ v) ((Word.whiskerR u₂ t').comp post)) (h₁.trans (braids_icTgt₂ pre u₁ u₂ v post).symm)
        ((xcK1bIC_brL₂ pre post u₁ u₂ v hw hs).trans h₂) := by
  have e := congrArg Iso.symm (icW_comp_left_rebrConj pre u₁ u₂ v post (A := C) (C := A) (M := icSrc₂ pre u₁ u₂ v post)
    h₂.symm h₁.symm (braids_icTgt₁ pre u₁ u₂ v post) rfl)
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, icW_symm] at e
  rw [e, xcK1bIC_icW'_free_left u₂ v hw hs, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebrConj_trans_rebr]

/-- **A braid-free first letter of the right block leaves it as context** (`icW'_comp_right_rebrConj`, its braid-free factor
absorbed). -/
theorem xcK1bIC_killR₁ (u : Word s s') (v₁ : Word t t₁) (v₂ : Word t₁ t') {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids = C.braids)
    (hw : ∀ p : List B, v₁.braidsAux p = [] := by intro p; simp only [Word.braidsAux]) :
    rebrConj A C (ctxIso pre (icW' u (v₁.comp v₂)) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) post) (h₁.trans (braids_icSrcR₁ pre u v₁ v₂ post))
        ((xcK1bIC_brR₁ pre post u v₁ v₂ hw).trans h₂) := by
  rw [icW'_comp_right_rebrConj pre u v₁ v₂ post (M := icTgtR₁ pre u v₁ v₂ post) h₁ h₂ rfl (braids_icTgtR₁ pre u v₁ v₂ post),
    xcK1bIC_icW'_free_right u v₁ hw, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebrConj_trans_rebr]

/-- **A braid-free last letter of the right block leaves it as context.** -/
theorem xcK1bIC_killR₂ (u : Word s s') (v₁ : Word t t₁) (v₂ : Word t₁ t') {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids = C.braids)
    (hw : ∀ p : List B, v₂.braidsAux p = [] := by intro p; simp only [Word.braidsAux]) :
    rebrConj A C (ctxIso pre (icW' u (v₁.comp v₂)) post) h₁ h₂ =
      rebrConj A C (ctxIso pre (icW' u v₁) ((Word.whiskerL s' v₂).comp post)) (h₁.trans (xcK1bIC_brR₂ pre post u v₁ v₂ hw))
        ((braids_icTgtR₂ pre u v₁ v₂ post).trans h₂) := by
  rw [icW'_comp_right_rebrConj pre u v₁ v₂ post (M := icSrcR₂ pre u v₁ v₂ post) h₁ h₂ (braids_icTgtR₁ pre u v₁ v₂ post) rfl,
    xcK1bIC_icW'_free_right u v₂ hw, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebr_trans_rebrConj]

end Kill

section Boundary

theorem xcK1bIC_br_rr₁ (u : Word s s') (v : Word t t') (R : Obj B) :
    (icTgt u (Word.whiskerR v R)).braids = ((Word.assocInv s t R).comp ((Word.whiskerR (icTgt u v) R).comp (Word.assoc s' t' R))).braids := by
  xcK1bIC_braids

theorem xcK1bIC_br_rr₂ (u : Word s s') (v : Word t t') (R : Obj B) :
    ((Word.assocInv s t R).comp ((Word.whiskerR (icSrc u v) R).comp (Word.assoc s' t' R))).braids = (icSrc u (Word.whiskerR v R)).braids := by
  xcK1bIC_braids

/-- `icW_rest_right` for `icW'`: an inert rest on the right of both blocks is `trW · R`. -/
theorem xcK1bIC_rest_right' (u : Word s s') (v : Word t t') (R : Obj B) :
    icW' u (Word.whiskerR v R) =
      rebrConj (icSrc u (Word.whiskerR v R)) (icTgt u (Word.whiskerR v R))
        (ctxIso (Word.assocInv s t R) (trW (icW' u v) R) (Word.assoc s' t' R)) (xcK1bIC_br_rr₂ u v R).symm (xcK1bIC_br_rr₁ u v R).symm := by
  rw [← icW_symm, icW_rest_right u v R (xcK1bIC_br_rr₁ u v R) (xcK1bIC_br_rr₂ u v R), rebrConj_symm, ctxIso_symm, trW_symm, icW_symm]

theorem xcK1bIC_br_rl₁ (Q : Obj B) (u : Word s s') (v : Word t t') :
    (icTgt (Word.whiskerL Q u) v).braids = ((Word.assoc Q s t).comp ((Word.whiskerL Q (icTgt u v)).comp (Word.assocInv Q s' t'))).braids := by
  xcK1bIC_braids

theorem xcK1bIC_br_rl₂ (Q : Obj B) (u : Word s s') (v : Word t t') :
    ((Word.assoc Q s t).comp ((Word.whiskerL Q (icSrc u v)).comp (Word.assocInv Q s' t'))).braids = (icSrc (Word.whiskerL Q u) v).braids := by
  xcK1bIC_braids

/-- `icW_rest_left` for `icW'`: an inert rest on the left of both blocks is `tlW Q ·`. -/
theorem xcK1bIC_rest_left' (Q : Obj B) (u : Word s s') (v : Word t t') :
    icW' (Word.whiskerL Q u) v =
      rebrConj (icSrc (Word.whiskerL Q u) v) (icTgt (Word.whiskerL Q u) v)
        (ctxIso (Word.assoc Q s t) (tlW Q (icW' u v)) (Word.assocInv Q s' t')) (xcK1bIC_br_rl₂ Q u v).symm (xcK1bIC_br_rl₁ Q u v).symm := by
  rw [← icW_symm, icW_rest_left Q u v (xcK1bIC_br_rl₁ Q u v) (xcK1bIC_br_rl₂ Q u v), rebrConj_symm, ctxIso_symm, tlW_symm, icW_symm]

theorem xcK1bIC_br_si₁ (u : Word s s') (Q : Obj B) (v : Word t t') :
    (icTgt (Word.whiskerR u Q) v).braids = ((Word.assoc s Q t).comp ((icTgt u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids := by
  xcK1bIC_braids

theorem xcK1bIC_br_si₂ (u : Word s s') (Q : Obj B) (v : Word t t') :
    ((Word.assoc s Q t).comp ((icSrc u (Word.whiskerL Q v)).comp (Word.assocInv s' Q t'))).braids = (icSrc (Word.whiskerR u Q) v).braids := by
  xcK1bIC_braids

/-- `icW_shift_inert` for `icW'`: an inert strand between the blocks moves into the right block. -/
theorem xcK1bIC_shift_inert' (u : Word s s') (Q : Obj B) (v : Word t t') :
    icW' (Word.whiskerR u Q) v =
      rebrConj (icSrc (Word.whiskerR u Q) v) (icTgt (Word.whiskerR u Q) v)
        (ctxIso (Word.assoc s Q t) (icW' u (Word.whiskerL Q v)) (Word.assocInv s' Q t')) (xcK1bIC_br_si₂ u Q v).symm (xcK1bIC_br_si₁ u Q v).symm := by
  rw [← icW_symm, icW_shift_inert u Q v (xcK1bIC_br_si₁ u Q v) (xcK1bIC_br_si₂ u Q v), rebrConj_symm, ctxIso_symm, icW_symm]

end Boundary

section TlTl

variable (P P' : Obj B) {n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {m₀ n₀ : Obj B}
  (pre : Word m₀ ((P.tensor P').tensor m)) (post : Word ((P.tensor P').tensor n) n₀)

theorem xcK1bIC_br_tltl₀ (w : Word m n) :
    (pre.comp ((Word.whiskerL (P.tensor P') w).comp post)).braids =
      ((pre.comp (Word.assoc P P' m)).comp ((Word.whiskerL P (Word.whiskerL P' w)).comp ((Word.assocInv P P' n).comp post))).braids := by
  xcK1bIC_braids

theorem xcK1bIC_br_tltl₁ (R : Obj B) (A : Word a (m₀.tensor R)) (D : Word (n₀.tensor R) b) (w : Word m n) :
    ((A.comp (Word.whiskerR pre R)).comp ((Word.whiskerR (Word.whiskerL (P.tensor P') w) R).comp ((Word.whiskerR post R).comp D))).braids =
      ((A.comp (Word.whiskerR (pre.comp (Word.assoc P P' m)) R)).comp ((Word.whiskerR (Word.whiskerL P (Word.whiskerL P' w)) R).comp
        ((Word.whiskerR ((Word.assocInv P P' n).comp post) R).comp D))).braids := by
  xcK1bIC_braids

/-- (C8' under `_ ⊗ U_R`) `U_{P ⊗ P'} ⊗ η` inside `trW · R` is `U_P ⊗ (U_{P'} ⊗ η)` in the context moved across the associator
(`rebrConj_tl_tl_assoc` lifted by `rebrConj_lift_trW`). -/
theorem xcK1bIC_tl_tl_trW (R : Obj B) (A : Word a (m₀.tensor R)) (D : Word (n₀.tensor R) b) {x y : Word a b}
    (h₁ : x.braids = ((A.comp (Word.whiskerR pre R)).comp ((Word.whiskerR (Word.whiskerL (P.tensor P') ws) R).comp
      ((Word.whiskerR post R).comp D))).braids)
    (h₂ : ((A.comp (Word.whiskerR pre R)).comp ((Word.whiskerR (Word.whiskerL (P.tensor P') wt) R).comp
      ((Word.whiskerR post R).comp D))).braids = y.braids) :
    rebrConj x y (ctxIso (A.comp (Word.whiskerR pre R)) (trW (tlW (P.tensor P') η) R) ((Word.whiskerR post R).comp D)) h₁ h₂ =
      rebrConj x y (ctxIso (A.comp (Word.whiskerR (pre.comp (Word.assoc P P' m)) R)) (trW (tlW P (tlW P' η)) R)
        ((Word.whiskerR ((Word.assocInv P P' n).comp post) R).comp D))
        (h₁.trans (xcK1bIC_br_tltl₁ P P' pre post R A D ws)) ((xcK1bIC_br_tltl₁ P P' pre post R A D wt).symm.trans h₂) := by
  refine rebrConj_lift_trW R (tlW (P.tensor P') η) pre post A D (tlW P (tlW P' η)) (pre.comp (Word.assoc P P' m))
    ((Word.assocInv P P' n).comp post) (xcK1bIC_br_tltl₀ P P' pre post ws) (xcK1bIC_br_tltl₀ P P' pre post wt).symm ?_ h₁ h₂ _ _
  exact (rebrConj_ctx _ pre pre post ((Word.assoc P P' n).comp ((Word.assocInv P P' n).comp post)) rfl (by xcK1bIC_braids) _ _).trans
    (rebrConj_tl_tl_assoc η P P' pre ((Word.assocInv P P' n).comp post) _ _)

end TlTl

end Tools


/-- η9 = IC(⟦4▷8⟧, ⟦3▷5⟧): blocks (3 5 6 7) | (4 8 9 10); canonical: ⟦3▷5⟧ against (X₆⊗X₇) ◁ ⟦4▷8⟧, T outside: the braids of its source and of the canonical form's source agree. -/
theorem xcK1bIC_eta9_src (d : TwoDualizableData A) :
    (icSrc ((Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))).comp (gr1p181 d)) (gr1p183 d)).braids = (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) ((((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerR (icSrc (Word.braid (Obj.atom A) (Obj.atom A)) (Word.whiskerL ((Obj.atom d.dual).tensor (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) ((((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- η9: the braids of the canonical form's target and of its target agree. -/
theorem xcK1bIC_eta9_tgt (d : TwoDualizableData A) :
    (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) ((((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerR (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) (Word.whiskerL ((Obj.atom d.dual).tensor (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) ((((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))).braids = (icTgt ((Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))).comp (gr1p181 d)) (gr1p183 d)).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **η9 in canonical form** (IC(⟦4▷8⟧, ⟦3▷5⟧): blocks (3 5 6 7) | (4 8 9 10); canonical: ⟦3▷5⟧ against (X₆⊗X₇) ◁ ⟦4▷8⟧, T outside). The generator's interchange `icW' u v` (a9fa's `xcK1b_nf_eta9`, blocks
`u`, `v` with associators and inert strands) equals, up to bookkeeping, the canonical single-letter interchange under whiskers,
in associator contexts. Route: split u₉ = a• ⊙ (b₃₅ ▷ (X₆⊗X₇)) ⊙ a (icW_comp_left_rebrConj through icW_symm, twice) and v₉ = a'• ⊙ (b₄₈ ▷ T) ⊙ a' (icW'_comp_right_rebrConj, twice); kill the four associator ICs (icW_braidfree_eq_rebr, xcK1bIC_icW'_braidfree_right); icW_rest_right (T out); icW_shift_inert (X₆⊗X₇ into the right block); the contexts `a`, `c` are the associator words between the two bracketings
(any braid-free words with these endpoints work: `rebrConj_ctx`). -/
theorem xcK1bIC_eta9 (d : TwoDualizableData A) :
    icW' ((Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))).comp (gr1p181 d)) (gr1p183 d) =
      rebrConj (icSrc ((Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))).comp (gr1p181 d)) (gr1p183 d)) (icTgt ((Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A))).comp (gr1p181 d)) (gr1p183 d))
        (ctxIso ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) ((((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (trW (icW' (Word.braid (Obj.atom A) (Obj.atom A)) (Word.whiskerL ((Obj.atom d.dual).tensor (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))) ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) ((((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))) (xcK1bIC_eta9_src d) (xcK1bIC_eta9_tgt d) := by
  refine (xcK1bIC_pad _ _).trans ?_
  refine (xcK1bIC_killL₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killL₂ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₂ _ _ _ _ _ _ _).trans ?_
  rw [xcK1bIC_rest_right', xcK1bIC_shift_inert']
  simp only [rebrConj_trW, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  exact rebrConj_ctx _ _ _ _ _ (by xcK1bIC_braids) (by xcK1bIC_braids) _ _

/-- η12 = IC(⟦4▷8⟧, ⟦3▷6⟧): blocks (5 3 6 7) | (4 8 9 10); canonical: X₅ ◁ (⟦3▷6⟧ against X₇ ◁ ⟦4▷8⟧), T outside: the braids of its source and of the canonical form's source agree. -/
theorem xcK1bIC_eta12_src (d : TwoDualizableData A) :
    (icSrc (gr1p213 d) (gr1p183 d)).braids = (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerR (Word.whiskerL (Obj.atom A) (icSrc (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- η12: the braids of the canonical form's target and of its target agree. -/
theorem xcK1bIC_eta12_tgt (d : TwoDualizableData A) :
    (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerR (Word.whiskerL (Obj.atom A) (icTgt (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))).braids = (icTgt (gr1p213 d) (gr1p183 d)).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **η12 in canonical form** (IC(⟦4▷8⟧, ⟦3▷6⟧): blocks (5 3 6 7) | (4 8 9 10); canonical: X₅ ◁ (⟦3▷6⟧ against X₇ ◁ ⟦4▷8⟧), T outside). The generator's interchange `icW' u v` (a9fa's `xcK1b_nf_eta12`, blocks
`u`, `v` with associators and inert strands) equals, up to bookkeeping, the canonical single-letter interchange under whiskers,
in associator contexts. Route: split u₁₂ = (X₅ ◁ a•) ⊙ (X₅ ◁ (b₃₆ ▷ X₇)) ⊙ (X₅ ◁ a) and v₁₂ as for η₉; kill the associator ICs; icW_rest_right (T out); icW_rest_left (X₅ out); icW_shift_inert (X₇ into the right block); the contexts `a`, `c` are the associator words between the two bracketings
(any braid-free words with these endpoints work: `rebrConj_ctx`). -/
theorem xcK1bIC_eta12 (d : TwoDualizableData A) :
    icW' (gr1p213 d) (gr1p183 d) =
      rebrConj (icSrc (gr1p213 d) (gr1p183 d)) (icTgt (gr1p213 d) (gr1p183 d))
        (ctxIso ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (trW (tlW (Obj.atom A) (icW' (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))) ((Word.assoc (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))) (xcK1bIC_eta12_src d) (xcK1bIC_eta12_tgt d) := by
  refine (xcK1bIC_pad _ _).trans ?_
  refine (xcK1bIC_killL₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killL₂ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₂ _ _ _ _ _ _ _).trans ?_
  rw [xcK1bIC_rest_right', xcK1bIC_rest_left', xcK1bIC_shift_inert']
  simp only [rebrConj_trW, trW_ctx_eq, rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  exact rebrConj_ctx _ _ _ _ _ (by xcK1bIC_braids) (by xcK1bIC_braids) _ _

/-- η14 = IC(⟦4▷8⟧, ⟦3▷7⟧): blocks (5 6 3 7) | (4 8 9 10); canonical: X₅ ◁ (X₆ ◁ (⟦3▷7⟧ against ⟦4▷8⟧)), T outside: the braids of its source and of the canonical form's source agree. -/
theorem xcK1bIC_eta14_src (d : TwoDualizableData A) :
    (icSrc ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A))).comp (gr1p228 d)) (gr1p183 d)).braids = (((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (icSrc (Word.braid (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- η14: the braids of the canonical form's target and of its target agree. -/
theorem xcK1bIC_eta14_tgt (d : TwoDualizableData A) :
    (((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))).comp ((Word.whiskerR (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))))).braids = (icTgt ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A))).comp (gr1p228 d)) (gr1p183 d)).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **η14 in canonical form** (IC(⟦4▷8⟧, ⟦3▷7⟧): blocks (5 6 3 7) | (4 8 9 10); canonical: X₅ ◁ (X₆ ◁ (⟦3▷7⟧ against ⟦4▷8⟧)), T outside). The generator's interchange `icW' u v` (a9fa's `xcK1b_nf_eta14`, blocks
`u`, `v` with associators and inert strands) equals, up to bookkeeping, the canonical single-letter interchange under whiskers,
in associator contexts. Route: split u₁₄ = a• ⊙ ((X₅⊗X₆) ◁ b₃₇) ⊙ a and v₁₄ as for η₉; kill the associator ICs; icW_rest_right (T out); icW_rest_left (X₅⊗X₆ out) then rebrConj_tl_tl_assoc (XiKillTools) for the two tlW layers; the contexts `a`, `c` are the associator words between the two bracketings
(any braid-free words with these endpoints work: `rebrConj_ctx`). -/
theorem xcK1bIC_eta14 (d : TwoDualizableData A) :
    icW' ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A))).comp (gr1p228 d)) (gr1p183 d) =
      rebrConj (icSrc ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A))).comp (gr1p228 d)) (gr1p183 d)) (icTgt ((Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A))).comp (gr1p228 d)) (gr1p183 d))
        (ctxIso ((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (trW (tlW (Obj.atom A) (tlW (Obj.atom d.dual) (icW' (Word.braid (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))) ((Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))) (xcK1bIC_eta14_src d) (xcK1bIC_eta14_tgt d) := by
  refine (xcK1bIC_pad _ _).trans ?_
  refine (xcK1bIC_killL₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killL₂ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₂ _ _ _ _ _ _ _).trans ?_
  rw [xcK1bIC_rest_right', xcK1bIC_rest_left']
  simp only [rebrConj_trW_rebrConj_ctx]
  rw [xcK1bIC_tl_tl_trW]
  simp only [ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  exact rebrConj_ctx _ _ _ _ _ (by xcK1bIC_braids) (by xcK1bIC_braids) _ _

/-- η10 = IC(⟦4▷7⟧, ⟦3▷5⟧): blocks (3 5 6) | (4 7 8 9 10); canonical: ⟦3▷5⟧ against X₆ ◁ ⟦4▷7⟧, R = X₈⊗T outside (= ρ₁₁'s cell): the braids of its source and of the canonical form's source agree. -/
theorem xcK1bIC_eta10_src (d : TwoDualizableData A) :
    (icSrc ((Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)).comp (gr1p195 d)) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d)))).braids = (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))).comp ((Word.whiskerR (icSrc (Word.braid (Obj.atom A) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- η10: the braids of the canonical form's target and of its target agree. -/
theorem xcK1bIC_eta10_tgt (d : TwoDualizableData A) :
    (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))).comp ((Word.whiskerR (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))).braids = (icTgt ((Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)).comp (gr1p195 d)) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d)))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **η10 in canonical form** (IC(⟦4▷7⟧, ⟦3▷5⟧): blocks (3 5 6) | (4 7 8 9 10); canonical: ⟦3▷5⟧ against X₆ ◁ ⟦4▷7⟧, R = X₈⊗T outside (= ρ₁₁'s cell)). The generator's interchange `icW' u v` (a9fa's `xcK1b_nf_eta10`, blocks
`u`, `v` with associators and inert strands) equals, up to bookkeeping, the canonical single-letter interchange under whiskers,
in associator contexts. Route: split u₁₀ = a• ⊙ (b₃₅ ▷ X₆) ⊙ a and v₁₀ = a'• ⊙ (b₄₇ ▷ R) ⊙ a'; kill the associator ICs; icW_rest_right (R out); icW_shift_inert (X₆ into the right block); the contexts `a`, `c` are the associator words between the two bracketings
(any braid-free words with these endpoints work: `rebrConj_ctx`). -/
theorem xcK1bIC_eta10 (d : TwoDualizableData A) :
    icW' ((Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)).comp (gr1p195 d)) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d))) =
      rebrConj (icSrc ((Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)).comp (gr1p195 d)) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d)))) (icTgt ((Word.assocInv (Obj.atom A) (Obj.atom A) (Obj.atom d.dual)).comp (gr1p195 d)) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d))))
        (ctxIso ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (trW (icW' (Word.braid (Obj.atom A) (Obj.atom A)) (Word.whiskerL (Obj.atom d.dual) (Word.braid (Obj.atom d.dual) (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))) (xcK1bIC_eta10_src d) (xcK1bIC_eta10_tgt d) := by
  refine (xcK1bIC_pad _ _).trans ?_
  refine (xcK1bIC_killL₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killL₂ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₂ _ _ _ _ _ _ _).trans ?_
  rw [xcK1bIC_rest_right', xcK1bIC_shift_inert']
  simp only [rebrConj_trW, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  exact rebrConj_ctx _ _ _ _ _ (by xcK1bIC_braids) (by xcK1bIC_braids) _ _

/-- η11 = IC(⟦4▷6⟧, ⟦3▷5⟧): blocks (3 5) | (4 6 7 8 9 10); canonical: ⟦3▷5⟧ against ⟦4▷6⟧, X₇⊗R outside (= ρ₁₂'s cell): the braids of its source and of the canonical form's source agree. -/
theorem xcK1bIC_eta11_src (d : TwoDualizableData A) :
    (icSrc (Word.braid (Obj.atom A) (Obj.atom A)) ((gr1p73 d).comp ((gr1p75 d).comp (gr1p77 d)))).braids = (((Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp ((Word.whiskerR (icSrc (Word.braid (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- η11: the braids of the canonical form's target and of its target agree. -/
theorem xcK1bIC_eta11_tgt (d : TwoDualizableData A) :
    (((Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))).comp ((Word.whiskerR (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))).braids = (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) ((gr1p73 d).comp ((gr1p75 d).comp (gr1p77 d)))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **η11 in canonical form** (IC(⟦4▷6⟧, ⟦3▷5⟧): blocks (3 5) | (4 6 7 8 9 10); canonical: ⟦3▷5⟧ against ⟦4▷6⟧, X₇⊗R outside (= ρ₁₂'s cell)). The generator's interchange `icW' u v` (a9fa's `xcK1b_nf_eta11`, blocks
`u`, `v` with associators and inert strands) equals, up to bookkeeping, the canonical single-letter interchange under whiskers,
in associator contexts. Route: split v₁₁ = a'• ⊙ (b₄₆ ▷ (X₇⊗R)) ⊙ a' (icW'_comp_right_rebrConj, twice); kill the two associator ICs; icW_rest_right (X₇⊗R out); the contexts `a`, `c` are the associator words between the two bracketings
(any braid-free words with these endpoints work: `rebrConj_ctx`). -/
theorem xcK1bIC_eta11 (d : TwoDualizableData A) :
    icW' (Word.braid (Obj.atom A) (Obj.atom A)) ((gr1p73 d).comp ((gr1p75 d).comp (gr1p77 d))) =
      rebrConj (icSrc (Word.braid (Obj.atom A) (Obj.atom A)) ((gr1p73 d).comp ((gr1p75 d).comp (gr1p77 d)))) (icTgt (Word.braid (Obj.atom A) (Obj.atom A)) ((gr1p73 d).comp ((gr1p75 d).comp (gr1p77 d))))
        (ctxIso ((Word.assoc (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.assocInv (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.assocInv ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (trW (icW' (Word.braid (Obj.atom A) (Obj.atom A)) (Word.braid (Obj.atom d.dual) (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) ((Word.assoc ((Obj.atom A).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.assoc (Obj.atom A) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))) (xcK1bIC_eta11_src d) (xcK1bIC_eta11_tgt d) := by
  refine (xcK1bIC_pad _ _).trans ?_
  refine (xcK1bIC_killR₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₂ _ _ _ _ _ _ _).trans ?_
  rw [xcK1bIC_rest_right']
  simp only [ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  exact rebrConj_ctx _ _ _ _ _ (by xcK1bIC_braids) (by xcK1bIC_braids) _ _

/-- η13 = IC(⟦4▷7⟧, ⟦3▷6⟧): blocks (5 3 6) | (4 7 8 9 10); canonical: X₅ ◁ (⟦3▷6⟧ against ⟦4▷7⟧ with R outside) (= ρ₁₃'s cell): the braids of its source and of the canonical form's source agree. -/
theorem xcK1bIC_eta13_src (d : TwoDualizableData A) :
    (icSrc (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d)))).braids = (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerR (icSrc (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- η13: the braids of the canonical form's target and of its target agree. -/
theorem xcK1bIC_eta13_tgt (d : TwoDualizableData A) :
    (((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerR (icTgt (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))).braids = (icTgt (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d)))).braids := by
  simp only [icSrc, icTgt, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **η13 in canonical form** (IC(⟦4▷7⟧, ⟦3▷6⟧): blocks (5 3 6) | (4 7 8 9 10); canonical: X₅ ◁ (⟦3▷6⟧ against ⟦4▷7⟧ with R outside) (= ρ₁₃'s cell)). The generator's interchange `icW' u v` (a9fa's `xcK1b_nf_eta13`, blocks
`u`, `v` with associators and inert strands) equals, up to bookkeeping, the canonical single-letter interchange under whiskers,
in associator contexts. Route: split v₁₃ = a'• ⊙ (b₄₇ ▷ R) ⊙ a'; kill the two associator ICs; icW_rest_right (R out); icW_rest_left (X₅ out); the contexts `a`, `c` are the associator words between the two bracketings
(any braid-free words with these endpoints work: `rebrConj_ctx`). -/
theorem xcK1bIC_eta13 (d : TwoDualizableData A) :
    icW' (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d))) =
      rebrConj (icSrc (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d)))) (icTgt (Word.whiskerL (Obj.atom A) (Word.braid (Obj.atom A) (Obj.atom d.dual))) ((gr1p91 d).comp ((gr1p95 d).comp (gr1p19 d))))
        (ctxIso ((Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp (Word.whiskerL (Obj.atom A) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (tlW (Obj.atom A) (trW (icW' (Word.braid (Obj.atom A) (Obj.atom d.dual)) (Word.braid (Obj.atom d.dual) (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) ((Word.whiskerL (Obj.atom A) (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))).comp ((Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))).comp ((Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp ((Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))).comp (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))) (xcK1bIC_eta13_src d) (xcK1bIC_eta13_tgt d) := by
  refine (xcK1bIC_pad _ _).trans ?_
  refine (xcK1bIC_killR₁ _ _ _ _ _ _ _).trans ?_
  refine (xcK1bIC_killR₂ _ _ _ _ _ _ _).trans ?_
  rw [xcK1bIC_rest_left', xcK1bIC_rest_right']
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  exact rebrConj_ctx _ _ _ _ _ (by xcK1bIC_braids) (by xcK1bIC_braids) _ _

end TwoDualizableData
end Cattrace
