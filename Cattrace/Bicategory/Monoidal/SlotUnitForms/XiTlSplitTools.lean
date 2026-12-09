import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2

/-!
# Deeper `tlW` splits and the nesting of a flat whisker (XiTlSplitTools)

`XiCoreL_AlignTools` turns the flat whisker `tlW (P ⊗ P') η` of an atom into the per-strand `tlW P (tlW P' η)` with the associator
and its inverse moved into the context, at depths 0, 1, 2 under left whiskerings (`xLal_tl_split₀/₁/₂`, each lifted from the
previous one by `rebrConj_lift_tlW`). The Reorder parts (`XiCoreL_ReorderParts_CD1`: the s5 split `hexRVar₁W X₄ X₈ X₁₀` under the
seven strands `X₁ X₅ X₆ X₇ X₉ X₂ X₃` against the interchange's flat block whisker `tlW s' η` of `icW'_natural_right_rebrConj`)
need depth 5 (`xLal_tl_split₅`; depths 3 and 4 are a8b00's `XiCoreL_AlignTools2`, same construction) and the composite: a flat whisker by a right-nested object of seven
strands equals the seven nested whiskers, in any braids-equal contexts (`xLal_tl_nest₇`; the twelve associator letters are
braid-free, so the contexts only need equal braids), and the continuation forms `icW'_natural_right_rebrConj_assoc`,
`ic_kill_free_assoc` of XiKillTools' naturality and kill bridge, for use inside a right-nested chain. Provenance: G2 worker a698 for `xL_reorderParts_CD1`, 2026-10-27; the
pattern is a8b00's (G3) in `XiCoreL_AlignTools`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section TlSplitDeep

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

set_option linter.unusedSimpArgs false in
/-- The depth-4 split with trivial outer context, in the shape `rebrConj_lift_tlW` wants. -/
theorem xLal_tl_split₄_bare (Q₁ Q₂ Q₃ Q₄ P P' : Obj B) :
    rebrConj ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') ws))))).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') wt))))).comp (Word.id _)))
        (ctxIso (Word.id _) (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW (P.tensor P') η))))) (Word.id _)) (id rfl) (id rfl) =
      rebrConj ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') ws))))).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') wt))))).comp (Word.id _)))
        (ctxIso (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assoc P P' m))))) (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW P (tlW P' η)))))) (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assocInv P P' n))))))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  rw [xLal_tl_split₄ η Q₁ Q₂ Q₃ Q₄ P P' (Word.id _) (Word.id _),
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW P (tlW P' η)))))) (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assoc P P' m))))) (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assocInv P P' n)))))
      (by simp only [Word.braids, Word.braidsAux, List.nil_append]) (by simp only [Word.braids, Word.braidsAux, List.append_nil])]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_split₅ (Q₁ Q₂ Q₃ Q₄ Q₅ P P' : Obj B) (w : Word m n) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor ((P.tensor P').tensor m))))))) (post : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor ((P.tensor P').tensor n)))))) b) :
    (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL (P.tensor P') w)))))).comp post)).braids =
      ((pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assoc P P' m))))))).comp
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL P (Word.whiskerL P' w))))))).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assocInv P P' n)))))).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- Depth 5: under `tlW Q₁ (… (tlW Q₅ ·))`. -/
theorem xLal_tl_split₅ (Q₁ Q₂ Q₃ Q₄ Q₅ P P' : Obj B) {a b : Obj B} (pre : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor ((P.tensor P').tensor m)))))))
    (post : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor ((P.tensor P').tensor n)))))) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL (P.tensor P') ws)))))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL (P.tensor P') wt)))))).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW (P.tensor P') η)))))) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assoc P P' m)))))))
          (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW P (tlW P' η))))))) ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assocInv P P' n)))))).comp post))
        (h₁.trans (xLal_braids_tl_split₅ Q₁ Q₂ Q₃ Q₄ Q₅ P P' ws pre post))
        ((xLal_braids_tl_split₅ Q₁ Q₂ Q₃ Q₄ Q₅ P P' wt pre post).symm.trans h₂) := by
  rw [rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW (P.tensor P') η)))))) (pre.comp (Word.whiskerL Q₁ (Word.id _)))
    ((Word.whiskerL Q₁ (Word.id _)).comp post) (xLal_braids_wl_id_pad_pre Q₁ pre) (xLal_braids_wl_id_pad_post Q₁ post)]
  exact rebrConj_lift_tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW (P.tensor P') η))))) (Word.id _) (Word.id _) pre post (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW P (tlW P' η))))))
    (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assoc P P' m))))) (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assocInv P P' n)))))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (xLal_tl_split₄_bare η Q₂ Q₃ Q₄ Q₅ P P') _ _ _ _

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_nest₇ (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ Q₇ : Obj B) (w : Word m n) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))).tensor m))
    (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))).tensor n) b) :
    (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))) w).comp post)).braids =
      (((((((pre.comp (Word.assoc Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇))))) m)).comp (Word.whiskerL Q₁ (Word.assoc Q₂ (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))) m))).comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc Q₃ (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇))) m)))).comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assoc Q₄ (Q₅.tensor (Q₆.tensor Q₇)) m))))).comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assoc Q₅ (Q₆.tensor Q₇) m)))))).comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assoc Q₆ Q₇ m))))))).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ (Word.whiskerL Q₇ w))))))).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.assocInv Q₆ Q₇ n)))))).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assocInv Q₅ (Q₆.tensor Q₇) n))))).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assocInv Q₄ (Q₅.tensor (Q₆.tensor Q₇)) n)))).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv Q₃ (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇))) n))).comp ((Word.whiskerL Q₁ (Word.assocInv Q₂ (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))) n)).comp ((Word.assocInv Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇))))) n).comp post)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- **A flat whisker by seven right-nested strands is the seven nested whiskers**, in any contexts with the braids of the
given ones (the twelve associator letters are braid-free): `xLal_tl_split₀ … ₅` and `rebrConj_ctx'`. -/
theorem xLal_tl_nest₇ (Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ Q₇ : Obj B) {a b : Obj B} (pre : Word a ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))).tensor m)) (post : Word ((Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))).tensor n) b)
    (pre' : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor (Q₇.tensor m)))))))) (post' : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor (Q₇.tensor n))))))) b)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))) ws).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))) wt).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ (Word.whiskerL Q₇ ws))))))).comp post')).braids)
    (h₂' : (pre'.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL Q₅ (Word.whiskerL Q₆ (Word.whiskerL Q₇ wt))))))).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))))) η) post) h₁ h₂ = rebrConj x y (ctxIso pre' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ (tlW Q₇ η))))))) post') h₁' h₂' := by
  rw [xLal_tl_split₀ η Q₁ (Q₂.tensor (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇))))) pre post,
    xLal_tl_split₁ η Q₁ Q₂ (Q₃.tensor (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇)))),
    xLal_tl_split₂ η Q₁ Q₂ Q₃ (Q₄.tensor (Q₅.tensor (Q₆.tensor Q₇))),
    xLal_tl_split₃ η Q₁ Q₂ Q₃ Q₄ (Q₅.tensor (Q₆.tensor Q₇)),
    xLal_tl_split₄ η Q₁ Q₂ Q₃ Q₄ Q₅ (Q₆.tensor Q₇),
    xLal_tl_split₅ η Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ Q₇,
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW Q₅ (tlW Q₆ (tlW Q₇ η))))))) pre' post'
      (by have := hp; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)
      (by have := hq; simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil] at this ⊢; exact this.symm)]

end TlSplitDeep

section AssocForms

/-- `icW'_natural_right_rebrConj` under a right-nested continuation `R` (for use inside a right-nested chain). -/
theorem icW'_natural_right_rebrConj_assoc {a b s s' t t' : Obj B} (pre : Word a (s.tensor t)) (u : Word s s') {v v' : Word t t'}
    (η : v.eval ≅ v'.eval) (post : Word (s'.tensor t') b) {A M M' C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc u v).comp post)).braids) (h₂ : (pre.comp ((icTgt u v).comp post)).braids = M.braids)
    (h₃ : M.braids = ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v).comp post)).braids)
    (h₄ : ((pre.comp (Word.whiskerR u t)).comp ((Word.whiskerL s' v').comp post)).braids = C.braids)
    (k₂ : (pre.comp ((Word.whiskerL s v').comp ((Word.whiskerR u t').comp post))).braids = M'.braids)
    (k₃ : M'.braids = (pre.comp ((icSrc u v').comp post)).braids) {Zc : a.eval ⟶ b.eval} (R : C.eval ≅ Zc) :
    rebrConj A M (ctxIso pre (icW' u v) post) h₁ h₂ ≪≫
        (rebrConj M C (ctxIso (pre.comp (Word.whiskerR u t)) (tlW s' η) post) h₃ h₄ ≪≫ R) =
      rebrConj A M' (ctxIso pre (tlW s η) ((Word.whiskerR u t').comp post)) (h₁.trans (braids_natR_src pre u post v)) k₂ ≪≫
        (rebrConj M' C (ctxIso pre (icW' u v') post) k₃ ((braids_natR_tgt pre u post v').trans h₄) ≪≫ R) := by
  rw [← Iso.trans_assoc, icW'_natural_right_rebrConj pre u η post h₁ h₂ h₃ h₄ k₂ k₃, Iso.trans_assoc]

/-- `ic_kill_free` under a right-nested continuation `R`. -/
theorem ic_kill_free_assoc {a b s m s' t t' : Obj B} (pre : Word a (s.tensor t)) (u₁ : Word s m) (u₂ : Word m s') (v : Word t t')
    (post : Word (s'.tensor t') b) (w : Word s s') (η : (u₁.comp u₂).eval ≅ w.eval) (hw : w.braids = []) {A M C : Word a b}
    (h₁ : A.braids = (pre.comp ((icTgt u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids)
    (k₁ : (pre.comp ((icSrc u₁ v).comp ((Word.whiskerR u₂ t').comp post))).braids = M.braids)
    (k₂ : M.braids = ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR (u₁.comp u₂) t').comp post)).braids)
    (h₂ : ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post)).braids = C.braids)
    (hw₂ : (icTgt w v).braids = (icSrc w v).braids)
    (hw₃ : (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post))).braids =
      ((pre.comp (Word.whiskerL s v)).comp ((Word.whiskerR w t').comp post)).braids)
    {Zc : a.eval ⟶ b.eval} (R : C.eval ≅ Zc) :
    rebrConj A M (ctxIso pre (icW u₁ v) ((Word.whiskerR u₂ t').comp post)) h₁ k₁ ≪≫
        (rebrConj M C (ctxIso (pre.comp (Word.whiskerL s v)) (trW η t') post) k₂ h₂ ≪≫ R) =
      rebrConj A (icSrc₁ pre u₁ u₂ v post) (ctxIso (pre.comp (Word.whiskerR u₁ t)) (icW' u₂ v) post)
          (h₁.trans (kill_free_br₁ pre u₁ u₂ v post)) rfl ≪≫
        (rebrConj (icSrc₁ pre u₁ u₂ v post) (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post)))
            (ctxIso pre (trW η t) ((Word.whiskerL s' v).comp post)) (kill_free_br₂ pre u₁ u₂ v post) rfl ≪≫
          (rebr (pre.comp ((Word.whiskerR w t).comp ((Word.whiskerL s' v).comp post))) C (hw₃.trans h₂) ≪≫ R)) := by
  rw [← Iso.trans_assoc, ic_kill_free pre u₁ u₂ v post w η hw h₁ k₁ k₂ h₂ hw₂ hw₃, Iso.trans_assoc, Iso.trans_assoc]

end AssocForms

end TwoDualizableData
end Cattrace
