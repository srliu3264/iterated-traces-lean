import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter

/-! # `XiCoreL_S1Id_TailIdTools`: a braid-free letter absorbed into an interchange block

G2 worker ad5f, 2026-10-27, for `XiCoreL_S1Id_Tail` (the identification of `xcLS1_chainLHS` with the refined chain
`xcLS1_tail_chainS`). Five factors of `xcLS1_chainLHS` carry an interchange `icW'`/`icW` whose block `u` is extended by a
braid-free letter (an associator) that the hole-chain `xcLS1_cellH` keeps in the context instead: `icW (w ⊙ u) v` (factor 4),
`icW' (u ⊙ w) v` (factors 10, 11, 12, 14). The interchange at a braid-free block is bookkeeping (`icW_braidfree_eq_rebr`), so
the letter moves into the context (`hic`, the braids of the two interchange words, is `simp` at concrete words): `icW_comp_left_rebrConj` splits the composite block, the braid-free half becomes a `rebr` and
is absorbed into the station. The `icW'` form is the `icW` form under `Iso.symm` (`rebrConj_symm`, `ctxIso_symm`, `icW'_symm` of
XiYangBaxter). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A braid-free letter `w` before the block `u` of an interchange moves into the context before the interchange. -/
theorem xcLS1_tailId_icW_free_left {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (w : Word s s') (u : Word s' s'')
    (v : Word t t') (post : Word (s''.tensor t') b) (hw : w.braids = []) (hic : (icTgt w v).braids = (icSrc w v).braids)
    {A C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt (w.comp u) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (w.comp u) v).comp post)).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerR w t)).comp ((icTgt u v).comp post)).braids)
    (h₂' : ((pre.comp (Word.whiskerR w t)).comp ((icSrc u v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW (w.comp u) v) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerR w t)) (icW u v) post) h₁' h₂' := by
  rw [icW_comp_left_rebrConj pre w u v post h₁ h₂ (M := icTgt₁ pre w u v post) rfl (braids_icTgt₁ pre w u v post),
    icW_braidfree_eq_rebr v w hw hic, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebrConj_trans_rebr]

/-- A braid-free letter `w` after the block `u` of an interchange moves into the context after the interchange. -/
theorem xcLS1_tailId_icW_free_right {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (w : Word s' s'')
    (v : Word t t') (post : Word (s''.tensor t') b) (hw : w.braids = []) (hic : (icTgt w v).braids = (icSrc w v).braids)
    {A C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt (u.comp w) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (u.comp w) v).comp post)).braids = C.braids)
    (h₁' : A.braids = (pre.comp ((icTgt u v).comp ((Word.whiskerR w t').comp post))).braids)
    (h₂' : (pre.comp ((icSrc u v).comp ((Word.whiskerR w t').comp post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW (u.comp w) v) post) h₁ h₂ =
      rebrConj A C (ctxIso pre (icW u v) ((Word.whiskerR w t').comp post)) h₁' h₂' := by
  rw [icW_comp_left_rebrConj pre u w v post h₁ h₂ (M := icSrc₂ pre u w v post) (braids_icTgt₁ pre u w v post) rfl,
    icW_braidfree_eq_rebr v w hw hic, ctxIso_rebr, rebrConj_eq_rebr _ _ rfl, rebr_trans_rebrConj]

/-- The `icW'` form of `xcLS1_tailId_icW_free_right`. -/
theorem xcLS1_tailId_icW'_free_right {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (w : Word s' s'')
    (v : Word t t') (post : Word (s''.tensor t') b) (hw : w.braids = []) (hic : (icTgt w v).braids = (icSrc w v).braids)
    {A C : Word a b} (h₁ : A.braids = (pre.comp ((icSrc (u.comp w) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (u.comp w) v).comp post)).braids = C.braids)
    (h₁' : A.braids = (pre.comp ((icSrc u v).comp ((Word.whiskerR w t').comp post))).braids)
    (h₂' : (pre.comp ((icTgt u v).comp ((Word.whiskerR w t').comp post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' (u.comp w) v) post) h₁ h₂ =
      rebrConj A C (ctxIso pre (icW' u v) ((Word.whiskerR w t').comp post)) h₁' h₂' := by
  rw [← Iso.symm_eq_iff, rebrConj_symm, rebrConj_symm, ctxIso_symm, ctxIso_symm, icW'_symm, icW'_symm, xcLS1_tailId_icW_free_right pre u w v post hw hic]

/-- The `(icW' (w ⊙ u) v).symm` form of `xcLS1_tailId_icW_free_left`, as `xcLS1_chainLHS` writes factor 4. -/
theorem xcLS1_tailId_icW'_symm_free_left {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (w : Word s s')
    (u : Word s' s'') (v : Word t t') (post : Word (s''.tensor t') b) (hw : w.braids = []) (hic : (icTgt w v).braids = (icSrc w v).braids)
    {A C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt (w.comp u) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (w.comp u) v).comp post)).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerR w t)).comp ((icTgt u v).comp post)).braids)
    (h₂' : ((pre.comp (Word.whiskerR w t)).comp ((icSrc u v).comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' (w.comp u) v).symm post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerR w t)) (icW' u v).symm post) h₁' h₂' :=
  xcLS1_tailId_icW_free_left pre w u v post hw hic h₁ h₂ h₁' h₂'

end TwoDualizableData

end Cattrace
