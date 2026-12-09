import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiExcursionLaw

/-! # `XiIcMergeTools`: two single interchanges of a letter past adjacent blocks are one block interchange

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcMergeTools`.

`icW'_comp_right_rebrConj` (XiKillTools) and `icW_comp_right_rebrConj` (XiExcursionLaw) split the block interchange `icW' u (v₁ ⊙ v₂)` /
`icW u (v₁ ⊙ v₂)` into the two single interchanges of `u` past `v₂` and past `v₁`; their right sides carry the proof terms
`h.trans (braids_ic…)`, so `rw` cannot use them right to left on two factors whose proofs are arbitrary. `icW'_comp_right_merge` and
`icW_comp_right_merge` are the same laws stated in the merging direction with free proofs on the two-factor side (and `_assoc` under a
right-nested continuation `R`). They turn the two outgoing (or returning) single moves of a displaced letter past the two letters of a block
into the block interchange that the excursion law (`XiExcursionLaw`) speaks about.

Written by G2 worker adec (2026-10-27), for the proof of `xL_reorderParts_XE2a`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Merge

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a b s s' t t' t'' : Obj B}
  (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'') (post : Word (s'.tensor t'') b)

/-- `u` past `v₂` (behind `v₁`), then `u` past `v₁`: the block interchange `icW' u (v₁ ⊙ v₂)` (`icW'_comp_right_rebrConj` merging). -/
theorem icW'_comp_right_merge {A M C : Word a b}
    (h₁ : A.braids = ((pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids)
    (h₄ : (pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids = C.braids) :
    rebrConj A M (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) post) h₁ h₂ ≪≫
        rebrConj M C (ctxIso pre (icW' u v₁) ((Word.whiskerL s' v₂).comp post)) h₃ h₄ =
      rebrConj A C (ctxIso pre (icW' u (v₁.comp v₂)) post) (h₁.trans (braids_icSrcR₁ pre u v₁ v₂ post).symm)
        ((braids_icTgtR₂ pre u v₁ v₂ post).symm.trans h₄) :=
  (icW'_comp_right_rebrConj pre u v₁ v₂ post (h₁.trans (braids_icSrcR₁ pre u v₁ v₂ post).symm)
    ((braids_icTgtR₂ pre u v₁ v₂ post).symm.trans h₄) h₂ h₃).symm

/-- `icW'_comp_right_merge` under a right-nested continuation `R`. -/
theorem icW'_comp_right_merge_assoc {A M C : Word a b}
    (h₁ : A.braids = ((pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids)
    (h₄ : (pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW' u v₂) post) h₁ h₂ ≪≫
        (rebrConj M C (ctxIso pre (icW' u v₁) ((Word.whiskerL s' v₂).comp post)) h₃ h₄ ≪≫ R) =
      rebrConj A C (ctxIso pre (icW' u (v₁.comp v₂)) post) (h₁.trans (braids_icSrcR₁ pre u v₁ v₂ post).symm)
        ((braids_icTgtR₂ pre u v₁ v₂ post).symm.trans h₄) ≪≫ R := by
  rw [← Iso.trans_assoc, icW'_comp_right_merge]

/-- `u` back past `v₁` (in front of `v₂`), then back past `v₂`: the block interchange `icW u (v₁ ⊙ v₂)` (`icW_comp_right_rebrConj`
merging). -/
theorem icW_comp_right_merge {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids)
    (h₂ : (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW u v₁) ((Word.whiskerL s' v₂).comp post)) h₁ h₂ ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW u v₂) post) h₃ h₄ =
      rebrConj A C (ctxIso pre (icW u (v₁.comp v₂)) post) (h₁.trans (braids_icTgtR₂ pre u v₁ v₂ post))
        ((braids_icSrcR₁ pre u v₁ v₂ post).trans h₄) :=
  (icW_comp_right_rebrConj pre u v₁ v₂ post (h₁.trans (braids_icTgtR₂ pre u v₁ v₂ post))
    ((braids_icSrcR₁ pre u v₁ v₂ post).trans h₄) h₃.symm h₂.symm).symm

/-- `icW_comp_right_merge` under a right-nested continuation `R`. -/
theorem icW_comp_right_merge_assoc {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids)
    (h₂ : (pre.comp ((icSrc u v₁).comp ((Word.whiskerL s' v₂).comp post))).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerL s v₁)).comp ((icTgt u v₂).comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerL s v₁)).comp ((icSrc u v₂).comp post)).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M (ctxIso pre (icW u v₁) ((Word.whiskerL s' v₂).comp post)) h₁ h₂ ≪≫
        (rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW u v₂) post) h₃ h₄ ≪≫ R) =
      rebrConj A C (ctxIso pre (icW u (v₁.comp v₂)) post) (h₁.trans (braids_icTgtR₂ pre u v₁ v₂ post))
        ((braids_icSrcR₁ pre u v₁ v₂ post).trans h₄) ≪≫ R := by
  rw [← Iso.trans_assoc, icW_comp_right_merge]

end Merge

end TwoDualizableData

end Cattrace
