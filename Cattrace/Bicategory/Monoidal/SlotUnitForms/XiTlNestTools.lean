import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2

/-!
# Nesting a flat whisker by four, five or six strands (XiTlNestTools)

`xLal_tl_nest₇` (`XiTlSplitTools`) turns the flat whisker `tlW (Q₁ ⊗ (… ⊗ Q₇)) η` of an atom into the seven nested per-strand
whiskers `tlW Q₁ (… (tlW Q₇ η))`, in any contexts with the braids of the given ones. This module is the same lemma for four,
five and six strands (`xLal_tl_nest₄`, `xLal_tl_nest₅`, `xLal_tl_nest₆`), from the splits `xLal_tl_split₀ … ₄` of
`XiCoreL_AlignTools`/`XiCoreL_AlignTools2` and `rebrConj_ctx'`; the associator letters moved into the contexts are braid-free,
so the contexts only need equal braids. Provenance: G2 worker a698 (generated from the pattern of `xLal_tl_nest₇`), for
adec's excursion part XE2a (the cell of A35⁻¹), 2026-10-27.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section TlNest

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

set_option linter.unusedSimpArgs false in
/-- **A flat whisker by 4 right-nested strands is the 4 nested whiskers**, in any contexts with the braids of the given ones
(the 6 associator letters are braid-free): `xLal_tl_split₀ … ₂` and `rebrConj_ctx'`; the pattern of `xLal_tl_nest₇`. -/
theorem xLal_tl_nest₄ (Q₁ Q₂ Q₃ Q₄ : Obj B) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor Q₄))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor Q₄))).tensor n) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor m))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor n)))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor Q₄))) ws).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor Q₄))) wt).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (ws))))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (wt))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor Q₄))) η) post) h₁ h₂ = rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (η))))) post') h₁' h₂' := by
  rw [xLal_tl_split₀ η Q₁ (Q₂.tensor (Q₃.tensor Q₄)) pre post,
    xLal_tl_split₁ η Q₁ Q₂ (Q₃.tensor Q₄),
    xLal_tl_split₂ η Q₁ Q₂ Q₃ Q₄,
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (η))))) pre' post'
      (by have := hp; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)
      (by have := hq; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)]

set_option linter.unusedSimpArgs false in
/-- **A flat whisker by 5 right-nested strands is the 5 nested whiskers**, in any contexts with the braids of the given ones
(the 8 associator letters are braid-free): `xLal_tl_split₀ … ₃` and `rebrConj_ctx'`; the pattern of `xLal_tl_nest₇`. -/
theorem xLal_tl_nest₅ (Q₁ Q₂ Q₃ Q₄ Q₅ : Obj B) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))).tensor n) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor m)))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor n))))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) ws).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) wt).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (ws)))))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (wt)))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅)))) η) post) h₁ h₂ = rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (η)))))) post') h₁' h₂' := by
  rw [xLal_tl_split₀ η Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor Q₅))) pre post,
    xLal_tl_split₁ η Q₁ Q₂ (Q₃.tensor (Q₄.tensor Q₅)),
    xLal_tl_split₂ η Q₁ Q₂ Q₃ (Q₄.tensor Q₅),
    xLal_tl_split₃ η Q₁ Q₂ Q₃ Q₄ Q₅,
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (η)))))) pre' post'
      (by have := hp; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)
      (by have := hq; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)]

set_option linter.unusedSimpArgs false in
/-- **A flat whisker by 6 right-nested strands is the 6 nested whiskers**, in any contexts with the braids of the given ones
(the 10 associator letters are braid-free): `xLal_tl_split₀ … ₄` and `rebrConj_ctx'`; the pattern of `xLal_tl_nest₇`. -/
theorem xLal_tl_nest₆ (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Obj B) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))).tensor n) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor m))))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor n)))))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) ws).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) wt).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ (ws))))))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ (wt))))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))))) η) post) h₁ h₂ = rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ (η))))))) post') h₁' h₂' := by
  rw [xLal_tl_split₀ η Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆)))) pre post,
    xLal_tl_split₁ η Q₁ Q₂ (Q₃.tensor (Q₄.tensor (Q₅.tensor Q₆))),
    xLal_tl_split₂ η Q₁ Q₂ Q₃ (Q₄.tensor (Q₅.tensor Q₆)),
    xLal_tl_split₃ η Q₁ Q₂ Q₃ Q₄ (Q₅.tensor Q₆),
    xLal_tl_split₄ η Q₁ Q₂ Q₃ Q₄ Q₅ Q₆,
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ (η))))))) pre' post'
      (by have := hp; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)
      (by have := hq; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)]

end TlNest

end TwoDualizableData
end Cattrace
