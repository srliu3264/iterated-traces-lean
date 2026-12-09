import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiKillTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.IcBlockShift

/-! # `XiExcursionLaw`: the excursion law — an interchange out, a cell on the block, the interchange back

Tool module (G3 worker a8b00, 2026-10-27; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiExcursionLaw`, prefix `xLal_`) for the
Reorder provers (`XiCoreL_ReorderParts_X*`, G2): the slot's "there-and-back" moves. A displaced letter is carried past a block by an
interchange, a cell acts on the block (hexagon split or merge, Yang–Baxter, `ν`, further interchanges inside the block), and the letter is
carried back past the changed block: the three `rebrConj` factors equal the cell alone, in the context where the block stood before the
excursion. The content is the naturality of the interchange in its blocks (`icW_natural_right_rebrConj`, IcBlockShift;
`icW'_natural_right_rebrConj`, XiKillTools; `icW_natural_left_rebrConj`, XiNormalForm), which carries the return interchange back through
the cell to meet the outgoing one, and the cancellation of the pair (`rebrConj_trans_symm_self`, MergeAssoc). Stations are free, the
braids proofs of the results are derived from the hypotheses with the landed braids lemmas (`braids_natR_src/tgt`, `braids_nat_src/tgt`).

Conventions (XiNormalForm): for `u : Word s s'` (the left block, on the lower strands) and `v : Word t t'` (the right block),
`icTgt u v = (u ▷ t) ⊙ (s' ◁ v)` (u first) and `icSrc u v = (s ◁ v) ⊙ (u ▷ t')` (v first); `icW u v : icTgt ≅ icSrc` (v moves to the
front, u to the back), `icW' u v : icSrc ≅ icTgt`.

* `xLal_excursion_right` / `xLal_excursion'_right`: the displaced letter is the LEFT block `u`, the cell `η : v.eval ≅ v'.eval` acts on
  the right block; outgoing `icW u v` (u to the back) or `icW' u v` (u to the front), return `icW' u v'` / `icW u v'`.
* `xLal_excursion_left` / `xLal_excursion'_left`: the displaced letter is the RIGHT block `v`, the cell `η : u.eval ≅ u'.eval` acts on
  the left block; outgoing `icW u v` (v to the front) or `icW' u v` (v to the back), return `icW' u' v` / `icW u' v`.
* `…_assoc`: the same under a right-nested continuation `R` (the form `rw` meets in a chain).
* `icW_comp_right_rebrConj`, `icW'_comp_left_rebrConj`: the two missing splittings of a block interchange into two single ones (the
  landed ones are `icW_comp_left_rebrConj` and `icW'_comp_right_rebrConj`), for the case where the cell acts on part of the displaced
  letter's partner block: split the block interchange, exchange the cell with the interchange of the untouched part
  (`rebrConj_exchange`), apply the law to the single interchange of the touched part.
* The ν-bridge (an excursion whose block is later killed) is the landed `ic_kill_right` (XiKillTools). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Excursion

variable {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (post : Word (s'.tensor t') b)

/-! ### The displaced letter is the left block `u`; the cell acts on the right block -/

section RightBlock

variable (u : Word s s') {v v' : Word t t'} (η : v.eval ≅ v'.eval)

/-- **Excursion, outgoing `icW`** (the letter `u` carried to the back of `v`, the cell on `v` in front, `u` carried back to the front of
`v'`): equals the cell on `v` behind `u`. -/
theorem xLal_excursion_right {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((Word.whiskerL s v).comp ((Word.whiskerR u t').comp post))).braids)
    (h₄ : (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icSrc u v').comp post)).braids) (h₆ : (pre.comp ((icTgt u v').comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) h₃ h₄ ≪≫
          rebrConj M' C (ctxIso pre (icW' u v') post) h₅ h₆) =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) (h₁.trans (braids_natR_tgt pre u post v))
        ((braids_natR_tgt pre u post v').symm.trans h₆) := by
  rw [← Iso.trans_assoc, icW_natural_right_rebrConj pre u η post h₁ h₂ h₃ h₄ (h₁.trans (braids_natR_tgt pre u post v)) rfl
    (braids_natR_tgt pre u post v').symm h₅.symm, Iso.trans_assoc, ← icW'_symm u v', ← ctxIso_symm, rebrConj_trans_symm_self, rebrConj_trans_rebr]

/-- **Excursion, outgoing `icW'`** (the letter `u` carried to the front of `v`, the cell on `v` behind, `u` carried back): equals the cell
on `v` in front of `u`. -/
theorem xLal_excursion'_right {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icTgt u v').comp post)).braids) (h₆ : (pre.comp ((icSrc u v').comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW' u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) h₃ h₄ ≪≫
          rebrConj M' C (ctxIso pre (icW u v') post) h₅ h₆) =
      rebrConj A C (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) (h₁.trans (braids_natR_src pre u post v))
        ((braids_natR_src pre u post v').symm.trans h₆) := by
  rw [← Iso.trans_assoc, icW'_natural_right_rebrConj pre u η post h₁ h₂ h₃ h₄ rfl (braids_natR_src pre u post v').symm,
    Iso.trans_assoc, ← icW_symm u v', ← ctxIso_symm, rebrConj_trans_symm_self, rebrConj_trans_rebr]

theorem xLal_excursion_right_assoc {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((Word.whiskerL s v).comp ((Word.whiskerR u t').comp post))).braids)
    (h₄ : (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icSrc u v').comp post)).braids) (h₆ : (pre.comp ((icTgt u v').comp post)).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M (ctxIso pre (icW u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) h₃ h₄ ≪≫
          (rebrConj M' C (ctxIso pre (icW' u v') post) h₅ h₆ ≪≫ R)) =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) (h₁.trans (braids_natR_tgt pre u post v))
        ((braids_natR_tgt pre u post v').symm.trans h₆) ≪≫ R := by
  rw [← xLal_excursion_right pre post u η h₁ h₂ h₃ h₄ h₅ h₆, Iso.trans_assoc, Iso.trans_assoc]

theorem xLal_excursion'_right_assoc {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icTgt u v').comp post)).braids) (h₆ : (pre.comp ((icSrc u v').comp post)).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M (ctxIso pre (icW' u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) h₃ h₄ ≪≫
          (rebrConj M' C (ctxIso pre (icW u v') post) h₅ h₆ ≪≫ R)) =
      rebrConj A C (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) (h₁.trans (braids_natR_src pre u post v))
        ((braids_natR_src pre u post v').symm.trans h₆) ≪≫ R := by
  rw [← xLal_excursion'_right pre post u η h₁ h₂ h₃ h₄ h₅ h₆, Iso.trans_assoc, Iso.trans_assoc]

end RightBlock

/-! ### The displaced letter is the right block `v`; the cell acts on the left block -/

section LeftBlock

variable {u u' : Word s s'} (η : u.eval ≅ u'.eval) (v : Word t t')

/-- **Excursion, outgoing `icW`** (the letter `v` carried to the front of `u`, the cell on `u` behind, `v` carried back): equals the cell
on `u` in front of `v`. -/
theorem xLal_excursion_left {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post)).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icSrc u' v).comp post)).braids) (h₆ : (pre.comp ((icTgt u' v).comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) h₃ h₄ ≪≫
          rebrConj M' C (ctxIso pre (icW' u' v) post) h₅ h₆) =
      rebrConj A C (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) (h₁.trans (braids_nat_src pre v post u))
        ((braids_nat_src pre v post u').symm.trans h₆) := by
  rw [← Iso.trans_assoc, icW_natural_left_rebrConj pre η v post h₁ h₂ h₃ h₄ rfl (braids_nat_src pre v post u').symm,
    Iso.trans_assoc, ← icW'_symm u' v, ← ctxIso_symm, rebrConj_trans_symm_self, rebrConj_trans_rebr]

/-- **Excursion, outgoing `icW'`** (the letter `v` carried to the back of `u`, the cell on `u` in front, `v` carried back): equals the
cell on `u` behind `v`. -/
theorem xLal_excursion'_left {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((Word.whiskerR u t).comp ((Word.whiskerL s' v).comp post))).braids)
    (h₄ : (pre.comp ((Word.whiskerR u' t).comp ((Word.whiskerL s' v).comp post))).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icTgt u' v).comp post)).braids) (h₆ : (pre.comp ((icSrc u' v).comp post)).braids = C.braids) :
    rebrConj A M (ctxIso pre (icW' u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) h₃ h₄ ≪≫
          rebrConj M' C (ctxIso pre (icW u' v) post) h₅ h₆) =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) (h₁.trans (braids_nat_tgt pre v post u))
        ((braids_nat_tgt pre v post u').symm.trans h₆) := by
  have e := icW_natural_left_rebrConj pre η v post (A := M) (M := pre.comp ((icSrc u v).comp post)) (C := C)
    (h₃.trans (braids_nat_src pre v post u).symm) rfl (braids_nat_tgt pre v post u)
    ((braids_nat_tgt pre v post u').symm.trans h₆) h₄ h₅
  rw [← e, ← Iso.trans_assoc, ← icW_symm u v, ← ctxIso_symm, rebrConj_trans_symm_self, rebr_trans_rebrConj]

theorem xLal_excursion_left_assoc {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u v).comp post)).braids) (h₂ : (pre.comp ((icSrc u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u t').comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR u' t').comp post)).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icSrc u' v).comp post)).braids) (h₆ : (pre.comp ((icTgt u' v).comp post)).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M (ctxIso pre (icW u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) h₃ h₄ ≪≫
          (rebrConj M' C (ctxIso pre (icW' u' v) post) h₅ h₆ ≪≫ R)) =
      rebrConj A C (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) (h₁.trans (braids_nat_src pre v post u))
        ((braids_nat_src pre v post u').symm.trans h₆) ≪≫ R := by
  rw [← xLal_excursion_left pre post η v h₁ h₂ h₃ h₄ h₅ h₆, Iso.trans_assoc, Iso.trans_assoc]

theorem xLal_excursion'_left_assoc {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = M.braids)
    (h₃ : M.braids = (pre.comp ((Word.whiskerR u t).comp ((Word.whiskerL s' v).comp post))).braids)
    (h₄ : (pre.comp ((Word.whiskerR u' t).comp ((Word.whiskerL s' v).comp post))).braids = M'.braids)
    (h₅ : M'.braids = (pre.comp ((icTgt u' v).comp post)).braids) (h₆ : (pre.comp ((icSrc u' v).comp post)).braids = C.braids)
    {Z : a.eval ⟶ b.eval} (R : C.eval ≅ Z) :
    rebrConj A M (ctxIso pre (icW' u v) post) h₁ h₂ ≪≫
        (rebrConj M M' (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) h₃ h₄ ≪≫
          (rebrConj M' C (ctxIso pre (icW u' v) post) h₅ h₆ ≪≫ R)) =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) (h₁.trans (braids_nat_tgt pre v post u))
        ((braids_nat_tgt pre v post u').symm.trans h₆) ≪≫ R := by
  rw [← xLal_excursion'_left pre post η v h₁ h₂ h₃ h₄ h₅ h₆, Iso.trans_assoc, Iso.trans_assoc]

end LeftBlock

end Excursion

/-! ### The two missing splittings of a block interchange (the landed ones: `icW_comp_left_rebrConj`, `icW'_comp_right_rebrConj`) -/

section Split

variable {a b s s' t t' t'' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') (v₁ : Word t t') (v₂ : Word t' t'')
  (post : Word (s'.tensor t'') b)

/-- `icW u (v₁ ⊙ v₂)`: the right block passes `u` to the front in two steps, `v₁` first. -/
theorem icW_comp_right_rebrConj {A M C : Word a b} (h₁ : A.braids = (pre.comp ((icTgt u (v₁.comp v₂)).comp post)).braids)
    (h₂ : (pre.comp ((icSrc u (v₁.comp v₂)).comp post)).braids = C.braids)
    (k₂ : (icTgtR₁ pre u v₁ v₂ post).braids = M.braids) (k₃ : M.braids = (icSrcR₂ pre u v₁ v₂ post).braids) :
    rebrConj A C (ctxIso pre (icW u (v₁.comp v₂)) post) h₁ h₂ =
      rebrConj A M (ctxIso pre (icW u v₁) ((Word.whiskerL s' v₂).comp post)) (h₁.trans (braids_icTgtR₂ pre u v₁ v₂ post).symm) k₃.symm ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v₁)) (icW u v₂) post) k₂.symm ((braids_icSrcR₁ pre u v₁ v₂ post).symm.trans h₂) := by
  have e := congrArg Iso.symm (icW'_comp_right_rebrConj pre u v₁ v₂ post (A := C) (M := M) (C := A) h₂.symm h₁.symm k₂ k₃)
  simpa only [rebrConj_symm, ctxIso_symm, icW'_symm, Iso.trans_symm] using e

end Split

section Split'

variable {a b s s' s'' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s s') (u₂ : Word s' s'') (v : Word t t')
  (post : Word (s''.tensor t') b)

/-- `icW' (u₁ ⊙ u₂) v`: the left block passes `v` to the front in two steps, `u₂` first. -/
theorem icW'_comp_left_rebrConj {A M C : Word a b} (h₁ : A.braids = (pre.comp ((icSrc (u₁.comp u₂) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (u₁.comp u₂) v).comp post)).braids = C.braids)
    (k₂ : (icTgt₁ pre u₁ u₂ v post).braids = M.braids) (k₃ : M.braids = (icSrc₂ pre u₁ u₂ v post).braids) :
    rebrConj A C (ctxIso pre (icW' (u₁.comp u₂) v) post) h₁ h₂ =
      rebrConj A M (ctxIso pre (icW' u₁ v) ((Word.whiskerR u₂ t').comp post)) (h₁.trans (braids_icTgt₂ pre u₁ u₂ v post).symm) k₃.symm ≪≫
        rebrConj M C (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post) k₂.symm ((braids_icSrc₁ pre u₁ u₂ v post).symm.trans h₂) := by
  have e := congrArg Iso.symm (icW_comp_left_rebrConj pre u₁ u₂ v post (A := C) (M := M) (C := A) h₂.symm h₁.symm k₂ k₃)
  simpa only [rebrConj_symm, ctxIso_symm, icW_symm, Iso.trans_symm] using e

end Split'

end TwoDualizableData

end Cattrace
