import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools

/-! # `XiCoreL_AlignTools2`: the whiskering-object split at depths 3 and 4

Companion of `XiCoreL_AlignTools` (G3 worker a8b00, 2026-10-27; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2`):
`xLal_tl_split₃`, `xLal_tl_split₄` — `tlW (P ⊗ P') η` under three, four left whiskerings becomes `tlW P (tlW P' η)` with the associator and
its inverse in the context (B1's atoms sit under up to four strands; `xLal_tl_split₀/₁/₂` cover B2). Each is the previous depth's bare
form (trivial context) lifted by `rebrConj_lift_tlW`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section TlSplitDeep

variable {m n : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_split₃ (Q₁ Q₂ Q₃ P P' : Obj B) (w : Word m n) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor ((P.tensor P').tensor m)))))
    (post : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor ((P.tensor P').tensor n)))) b) :
    (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') w)))).comp post)).braids =
      ((pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assoc P P' m))))).comp
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL P (Word.whiskerL P' w))))).comp
          ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assocInv P P' n)))).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The depth-2 split with trivial outer context, in the shape `rebrConj_lift_tlW` wants. -/
theorem xLal_tl_split₂_bare (Q₁ Q₂ P P' : Obj B) :
    rebrConj ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') ws))).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') wt))).comp (Word.id _)))
        (ctxIso (Word.id _) (tlW Q₁ (tlW Q₂ (tlW (P.tensor P') η))) (Word.id _)) (id rfl) (id rfl) =
      rebrConj ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') ws))).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL (P.tensor P') wt))).comp (Word.id _)))
        (ctxIso (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m))) (tlW Q₁ (tlW Q₂ (tlW P (tlW P' η))))
          (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n))))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  rw [xLal_tl_split₂ η Q₁ Q₂ P P' (Word.id _) (Word.id _),
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW P (tlW P' η)))) (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assoc P P' m)))
      (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.assocInv P P' n)))
      (by simp only [Word.braids, Word.braidsAux, List.nil_append]) (by simp only [Word.braids, Word.braidsAux, List.append_nil])]

set_option linter.unusedSimpArgs false in
/-- Depth 3: under `tlW Q₁ (tlW Q₂ (tlW Q₃ ·))`. -/
theorem xLal_tl_split₃ (Q₁ Q₂ Q₃ P P' : Obj B) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor ((P.tensor P').tensor m)))))
    (post : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor ((P.tensor P').tensor n)))) b) {x y : Word a b}
    (h₁ : x.braids = (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') ws)))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') wt)))).comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW (P.tensor P') η)))) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assoc P P' m)))))
          (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW P (tlW P' η)))))
          ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assocInv P P' n)))).comp post))
        (h₁.trans (xLal_braids_tl_split₃ Q₁ Q₂ Q₃ P P' ws pre post))
        ((xLal_braids_tl_split₃ Q₁ Q₂ Q₃ P P' wt pre post).symm.trans h₂) := by
  rw [rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW (P.tensor P') η)))) (pre.comp (Word.whiskerL Q₁ (Word.id _)))
    ((Word.whiskerL Q₁ (Word.id _)).comp post) (xLal_braids_wl_id_pad_pre Q₁ pre) (xLal_braids_wl_id_pad_post Q₁ post)]
  exact rebrConj_lift_tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW (P.tensor P') η))) (Word.id _) (Word.id _) pre post
    (tlW Q₂ (tlW Q₃ (tlW P (tlW P' η)))) (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assoc P P' m)))
    (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assocInv P P' n)))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (xLal_tl_split₂_bare η Q₂ Q₃ P P') _ _ _ _

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xLal_braids_tl_split₄ (Q₁ Q₂ Q₃ Q₄ P P' : Obj B) (w : Word m n) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor ((P.tensor P').tensor m))))))
    (post : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor ((P.tensor P').tensor n))))) b) :
    (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') w))))).comp post)).braids =
      ((pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assoc P P' m)))))).comp
        ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL P (Word.whiskerL P' w)))))).comp
          ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assocInv P P' n))))).comp post))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

set_option linter.unusedSimpArgs false in
/-- The depth-3 split with trivial outer context, in the shape `rebrConj_lift_tlW` wants. -/
theorem xLal_tl_split₃_bare (Q₁ Q₂ Q₃ P P' : Obj B) :
    rebrConj ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') ws)))).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') wt)))).comp (Word.id _)))
        (ctxIso (Word.id _) (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW (P.tensor P') η)))) (Word.id _)) (id rfl) (id rfl) =
      rebrConj ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') ws)))).comp (Word.id _)))
        ((Word.id _).comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL (P.tensor P') wt)))).comp (Word.id _)))
        (ctxIso (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assoc P P' m))))
          (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW P (tlW P' η)))))
          (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assocInv P P' n)))))
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
        (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) := by
  rw [xLal_tl_split₃ η Q₁ Q₂ Q₃ P P' (Word.id _) (Word.id _),
    rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW P (tlW P' η)))))
      (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assoc P P' m))))
      (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.assocInv P P' n))))
      (by simp only [Word.braids, Word.braidsAux, List.nil_append]) (by simp only [Word.braids, Word.braidsAux, List.append_nil])]

set_option linter.unusedSimpArgs false in
/-- Depth 4: under `tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ ·)))`. -/
theorem xLal_tl_split₄ (Q₁ Q₂ Q₃ Q₄ P P' : Obj B) {a b : Obj B}
    (pre : Word a (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor ((P.tensor P').tensor m))))))
    (post : Word (Q₁.tensor (Q₂.tensor (Q₃.tensor (Q₄.tensor ((P.tensor P').tensor n))))) b) {x y : Word a b}
    (h₁ : x.braids =
      (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') ws))))).comp post)).braids)
    (h₂ : (pre.comp ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.whiskerL (P.tensor P') wt))))).comp post)).braids =
      y.braids) :
    rebrConj x y (ctxIso pre (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW (P.tensor P') η))))) post) h₁ h₂ =
      rebrConj x y (ctxIso (pre.comp (Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assoc P P' m))))))
          (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW P (tlW P' η))))))
          ((Word.whiskerL Q₁ (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assocInv P P' n))))).comp post))
        (h₁.trans (xLal_braids_tl_split₄ Q₁ Q₂ Q₃ Q₄ P P' ws pre post))
        ((xLal_braids_tl_split₄ Q₁ Q₂ Q₃ Q₄ P P' wt pre post).symm.trans h₂) := by
  rw [rebrConj_ctx' (tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW (P.tensor P') η))))) (pre.comp (Word.whiskerL Q₁ (Word.id _)))
    ((Word.whiskerL Q₁ (Word.id _)).comp post) (xLal_braids_wl_id_pad_pre Q₁ pre) (xLal_braids_wl_id_pad_post Q₁ post)]
  exact rebrConj_lift_tlW Q₁ (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW (P.tensor P') η)))) (Word.id _) (Word.id _) pre post
    (tlW Q₂ (tlW Q₃ (tlW Q₄ (tlW P (tlW P' η))))) (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assoc P P' m))))
    (Word.whiskerL Q₂ (Word.whiskerL Q₃ (Word.whiskerL Q₄ (Word.assocInv P P' n))))
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])
    (xLal_tl_split₃_bare η Q₂ Q₃ Q₄ P P') _ _ _ _

end TlSplitDeep

end TwoDualizableData

end Cattrace
