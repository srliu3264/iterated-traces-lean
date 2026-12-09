import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiTlMergeTools`: two nested whiskers merge into the whisker by the tensor (depths 0–2)

Module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiTlMergeTools`.

`xLal_tl_split₀/₁/₂` (XiCoreL_AlignTools) split `tlW (P ⊗ P') η` into `tlW P (tlW P' η)` under `k` outer whiskers `Q₁ … Qₖ`, with the
proof terms `h.trans (xLal_braids_tl_split…)` on the nested side; `rw` cannot use them right to left on a factor whose proofs are
arbitrary. `xLal_tl_merge₀/₁/₂` are the same laws in the merging direction with free proofs on the nested side: they re-bracket the
whisker object of a cell (a displaced letter's object as the lower block of one excursion, the next letter's target object for the next
one), together with `xLal_tl_nest₄/₅/₆` (XiTlNestTools) which take a right-nested object apart.

Written by G2 worker adec (2026-10-27), for the excursion steps of `xL_reorderParts_XE2a`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Merge

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

/-- `tlW P (tlW P' η)` between the associators is `tlW (P ⊗ P') η` (`xLal_tl_split₀` merging). -/
theorem xLal_tl_merge₀ (P P' : Obj B) {a b : Obj B} (pre : Word a ((P.tensor P').tensor m)) (post : Word ((P.tensor P').tensor n) b)
    {x y : Word a b}
    (h₁ : x.braids = ((pre.comp (Word.assoc P P' m)).comp ((Word.whiskerL P (Word.whiskerL P' ws)).comp ((Word.assocInv P P' n).comp post))).braids)
    (h₂ : ((pre.comp (Word.assoc P P' m)).comp ((Word.whiskerL P (Word.whiskerL P' wt)).comp ((Word.assocInv P P' n).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso (pre.comp (Word.assoc P P' m)) (tlW P (tlW P' η)) ((Word.assocInv P P' n).comp post)) h₁ h₂ =
      rebrConj x y (ctxIso pre (tlW (P.tensor P') η) post) (h₁.trans (xLal_braids_tl_split P P' ws pre post).symm)
        ((xLal_braids_tl_split P P' wt pre post).trans h₂) :=
  (xLal_tl_split₀ η P P' pre post _ _).symm

/-- `xLal_tl_split₁` merging: under one outer whisker `Q`. -/
theorem xLal_tl_merge₁ (Q P P' : Obj B) {a b : Obj B} (pre : Word a (Q.tensor ((P.tensor P').tensor m)))
    (post : Word (Q.tensor ((P.tensor P').tensor n)) b) {x y : Word a b}
    (h₁ : x.braids = ((pre.comp (Word.whiskerL Q (Word.assoc P P' m))).comp ((Word.whiskerL Q (Word.whiskerL P (Word.whiskerL P' ws))).comp
      ((Word.whiskerL Q (Word.assocInv P P' n)).comp post))).braids)
    (h₂ : ((pre.comp (Word.whiskerL Q (Word.assoc P P' m))).comp ((Word.whiskerL Q (Word.whiskerL P (Word.whiskerL P' wt))).comp
      ((Word.whiskerL Q (Word.assocInv P P' n)).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q (Word.assoc P P' m))) (tlW Q (tlW P (tlW P' η)))
        ((Word.whiskerL Q (Word.assocInv P P' n)).comp post)) h₁ h₂ =
      rebrConj x y (ctxIso pre (tlW Q (tlW (P.tensor P') η)) post) (h₁.trans (xLal_braids_tl_split₁ Q P P' ws pre post).symm)
        ((xLal_braids_tl_split₁ Q P P' wt pre post).trans h₂) :=
  (xLal_tl_split₁ η Q P P' pre post _ _).symm

/-- `xLal_tl_split₂` merging: under two outer whiskers `Q₁ Q₂`. -/
theorem xLal_tl_merge₂ (Q₁ Q₂ P P' : Obj B) {a b : Obj B} (pre : Word a (Q₁.tensor (Q₂.tensor ((P.tensor P').tensor m))))
    (post : Word (Q₁.tensor (Q₂.tensor ((P.tensor P').tensor n))) b) {x y : Word a b}
    (h₁ : x.braids = ((pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m)))).comp
      ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P (Word.whiskerL P' ws)))).comp
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n))).comp post))).braids)
    (h₂ : ((pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m)))).comp
      ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL P (Word.whiskerL P' wt)))).comp
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n))).comp post))).braids = y.braids) :
    rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m)))) (tlW Q₁ (tlW Q₂ (tlW P (tlW P' η))))
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n))).comp post)) h₁ h₂ =
      rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (tlW (P.tensor P') η))) post) (h₁.trans (xLal_braids_tl_split₂ Q₁ Q₂ P P' ws pre post).symm)
        ((xLal_braids_tl_split₂ Q₁ Q₂ P P' wt pre post).trans h₂) :=
  (xLal_tl_split₂ η Q₁ Q₂ P P' pre post _ _).symm

end Merge

end TwoDualizableData

end Cattrace
