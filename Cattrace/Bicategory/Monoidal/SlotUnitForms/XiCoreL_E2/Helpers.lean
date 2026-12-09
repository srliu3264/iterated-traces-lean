import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift

/-!
# `XiCoreL_E2` helpers (`xcLE2_`)

Two small derived laws for the core `XiCoreL_E2`, both from landed modules:

* `xcLE2_icW_comp_right_rebrConj`: the composite-right-block law in the `icW` orientation (the `symm` of XiKillTools'
  `icW'_comp_right_rebrConj`), used for `⟦2▷9⟧` passing the two letters `⟦4▷10⟧ ⟦3▷10⟧` versus their merge `⟦(3 4)▷10⟧`;
* `xcLE2_tlW_rebracket`: a flat whisker `U_S ⊗ θ` moves across a braid-free rebracketing `α ⊗ U` of its strands
  (IcBlockShift's `icW_natural_right_rebrConj` with the braid-free interchanges absorbed as `Cell.interchange`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section CompRight

variable {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
  (post : Word (s'.tensor t'') b)

/-- **The interchange at a composite right block is the two interchanges in their contexts**, in the `icW` orientation
(`icTgt → icSrc`): the `symm` of `icW'_comp_right_rebrConj` (XiKillTools). -/
theorem xcLE2_icW_comp_right_rebrConj {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids = C.braids)
    (k₂ : (icSrcR₂ pre u v₁ v₂ post).braids = M.braids) (k₃ : M.braids = (icTgtR₁ pre u v₁ v₂ post).braids) :
    rebrConj A C (ctxIso pre (icW u (v₁.comp v₂)) post) h₁ h₂ =
      rebrConj A M (ctxIso pre (icW u v₁) ((Word.whiskerL s' v₂).comp post)) (h₁.trans (braids_icTgtR₂ pre u v₁ v₂ post).symm) k₂ ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW u v₂) post) k₃
          ((braids_icSrcR₁ pre u v₁ v₂ post).symm.trans h₂) := by
  have h := congrArg Iso.symm
    (icW'_comp_right_rebrConj pre u v₁ v₂ post (A := C) (M := M) (C := A) h₂.symm h₁.symm k₃.symm k₂.symm)
  simp only [Iso.trans_symm, rebrConj_symm, ctxIso_symm, icW'_symm] at h
  exact h

end CompRight

section Rebracket

variable {a b S S' m n : Obj B} (α : Word S' S) {ws wt : Word m n} (θ : ws.eval ≅ wt.eval)
  (pre : Word a (S'.tensor m)) (post : Word (S.tensor n) b)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLE2_braids_icTgt_icSrc (hα : α.braids = []) (hS : S'.strands = S.strands) (w : Word m n) :
    (icTgt α w).braids = (icSrc α w).braids := by
  simp only [Word.braids, Word.braidsAux, hα, hS, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLE2_braids_rebr_src :
    ((pre.comp (Word.whiskerR α m)).comp ((Word.whiskerL S ws).comp post)).braids =
      (pre.comp ((icTgt α ws).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLE2_braids_rebr_tgt :
    (pre.comp ((icSrc α wt).comp post)).braids =
      (pre.comp ((Word.whiskerL S' wt).comp ((Word.whiskerR α n).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- **A flat whisker moves across a bracketing of its strands**: `U_S ⊗ θ` after the braid-free `α ⊗ U_m` (`α : S' ⟶ S`) is
`U_{S'} ⊗ θ` before `α ⊗ U_n` — the interchanges of `α` with `θ`'s block are bookkeeping (`Cell.interchange`), so this is
`icW_natural_right_rebrConj` (IcBlockShift) with the interchanges absorbed. -/
theorem xcLE2_tlW_rebracket (hα : α.braids = []) (hS : S'.strands = S.strands) {x y : Word a b}
    (h₁ : x.braids = ((pre.comp (Word.whiskerR α m)).comp ((Word.whiskerL S ws).comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerR α m)).comp ((Word.whiskerL S wt).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre.comp ((Word.whiskerL S' ws).comp ((Word.whiskerR α n).comp post))).braids)
    (h₂' : (pre.comp ((Word.whiskerL S' wt).comp ((Word.whiskerR α n).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso (pre.comp (Word.whiskerR α m)) (tlW S θ) post) h₁ h₂ =
      rebrConj x y (ctxIso pre (tlW S' θ) ((Word.whiskerR α n).comp post)) h₁' h₂' := by
  have H := icW_natural_right_rebrConj pre α θ post (A := x) (M := pre.comp ((icSrc α ws).comp post))
    (M' := pre.comp ((icTgt α wt).comp post)) (C := y)
    (h₁.trans (xcLE2_braids_rebr_src α pre post)) rfl
    (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) h₂'
    h₁ (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) rfl
    ((xcLE2_braids_rebr_tgt α pre post).trans h₂')
  have e₁ : icW α ws = rebr (icTgt α ws) (icSrc α ws) (xcLE2_braids_icTgt_icSrc α hα hS ws) :=
    (rebr_eq_cell (Cell.interchange α ws (Or.inl hα)) _).symm
  have e₂ : icW α wt = rebr (icTgt α wt) (icSrc α wt) (xcLE2_braids_icTgt_icSrc α hα hS wt) :=
    (rebr_eq_cell (Cell.interchange α wt (Or.inl hα)) _).symm
  rw [e₁, e₂, ctxIso_rebr, ctxIso_rebr] at H
  have H' := congrArg Iso.hom H
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans] at H'
  erw [rebrConj_hom] at H'
  erw [rebr_hom_trans_assoc] at H'
  ext
  simp only [rebrConj_hom]
  exact H'.symm

end Rebracket

end TwoDualizableData

end Cattrace
