import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools

/-! # `XiIcSymmTools`: an inverse atom as the inverse of a factor; block congruence for `icW`

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcSymmTools`.

* `rebrConj_symm_free`: a factor whose cell is an inverse, `rebrConj x y η.symm h₁ h₂`, is the inverse of the factor of `η` between the
  swapped stations — `rebrConj_symm` (MergeAssoc) read right to left with free proofs, so that the laws stated for `icW'` factors
  (`XiIcCongrTools`, `XiCoreL_AlignTools`) can be applied under the inverse by `rw`, and `rebrConj_symm` / `ctxIso_symm` / `tlW_symm`
  bring the inverse back inside afterwards.
* `rebrConj_icW_congr_right`: `rebrConj_icW'_congr_right` for the direction `icW` (the right block replaced by a braids-equal word of the
  same type), by the same inversion.

Written by G2 worker adec (2026-10-27), for the excursion steps of `xL_reorderParts_XE2a`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section SymmFree

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {s t : Obj B} {x y w₁ w₂ : Word s t}

/-- A factor with an inverse cell is the inverse of the factor with the cell (`rebrConj_symm`, free proofs on the inverse side). -/
theorem rebrConj_symm_free (η : w₁.eval ≅ w₂.eval) (h₁ : x.braids = w₂.braids) (h₂ : w₁.braids = y.braids) :
    rebrConj x y η.symm h₁ h₂ = (rebrConj y x η h₂.symm h₁.symm).symm := by
  rw [rebrConj_symm]

end SymmFree

end BraidedMonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section CongrIcW

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a b s s' t t' : Obj B}

/-- `rebrConj_icW'_congr_right` for the direction `icW`: the right block replaced by a braids-equal word of the same type. -/
theorem rebrConj_icW_congr_right (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'} (hv : v.braids = v'.braids)
    (post : Word (s'.tensor t') b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = C.braids)
    (k₁ : A.braids = (pre.comp ((icTgt u v').comp post)).braids) (k₂ : (pre.comp ((icSrc u v').comp post)).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW u v) post) h₁ h₂ = rebrConj A C (ctxIso pre (icW u v') post) k₁ k₂ := by
  rw [← icW'_symm u v, ← icW'_symm u v', ← ctxIso_symm, ← ctxIso_symm, rebrConj_symm_free, rebrConj_symm_free,
    rebrConj_icW'_congr_right pre u hv post h₂.symm h₁.symm k₂.symm k₁.symm]

end CongrIcW

end TwoDualizableData

end Cattrace
