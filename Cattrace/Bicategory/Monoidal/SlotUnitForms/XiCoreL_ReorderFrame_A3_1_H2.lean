import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK1bIC

/-! # `XiCoreL_ReorderFrame_A3_1_H2`: the bundle whisker inside the left block of an interchange, flat vs nested (layer A, for `xL_rf_A3_1`)

G2 worker aed0 for ad64's layer A (`xL_rf_A3_1`), 2026-10-27. The refined hole atoms carry the bundle as ONE left whisker
`icW' (Word.whiskerL (P₁ ⊗ (P₂ ⊗ P₃)) u) v`, the ten-strand atoms of `XiCoreL_ReorderFrame_F*` as THREE nested whiskers
`icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v`. In a `rebrConj` context the two agree up to the braids of the
contexts (`xL_rfA3_1_icW'_nest₃`, and `_symm` for the inverse atoms): both sides are brought to the normal form
`ctxIso _ (tlW P₁ (tlW P₂ (tlW P₃ (icW' u v)))) _` by `icW'_rest_left` (XiIcCongrTools: the whisker leaves the interchange as a `tlW`
between associators; its braids sides are `xcK1bIC_br_rl₁/₂`, XiCoreK1bIC), the flattening laws `rebrConj_tlW`, `tlW_ctx_eq`, `ctxIso_rebrConj`, `rebrConj_conj`, `rebrConj_ctx_nest`
(MergeAssoc), and on the flat side the splits `xLal_tl_split₀`, `xLal_tl_split₁` (XiCoreL_AlignTools); the contexts then differ by
associator letters only (`rebrConj_ctx'`). Generic in the strands and the blocks; no `sorry`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false in
/-- **The flat bundle whisker in the left block of an interchange is the three nested whiskers**, in any contexts with the braids of
the given ones (the associator letters that appear are braid-free). -/
theorem xL_rfA3_1_icW'_nest₃ (P₁ P₂ P₃ : Obj B) {a a' b b' x₀ y₀ : Obj B} (u : Word a a') (v : Word b b')
    (pre : Word x₀ (((P₁.tensor (P₂.tensor P₃)).tensor a).tensor b))
    (post : Word (((P₁.tensor (P₂.tensor P₃)).tensor a').tensor b') y₀)
    (pre' : Word x₀ ((P₁.tensor (P₂.tensor (P₃.tensor a))).tensor b))
    (post' : Word ((P₁.tensor (P₂.tensor (P₃.tensor a'))).tensor b') y₀)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word x₀ y₀}
    (h₁ : x.braids = (pre.comp ((icSrc (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post')).braids)
    (h₂' : (pre'.comp ((icTgt (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v) post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v) post') h₁' h₂' := by
  rw [icW'_rest_left (P₁.tensor (P₂.tensor P₃)) u v (xcK1bIC_br_rl₁ _ u v) (xcK1bIC_br_rl₂ _ u v),
    icW'_rest_left P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u)) v (xcK1bIC_br_rl₁ _ _ v)
      (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₂ (Word.whiskerL P₃ u) v (xcK1bIC_br_rl₁ _ _ v) (xcK1bIC_br_rl₂ _ _ v),
    icW'_rest_left P₃ u v (xcK1bIC_br_rl₁ _ u v) (xcK1bIC_br_rl₂ _ u v)]
  simp only [rebrConj_tlW, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [xLal_tl_split₀, xLal_tl_split₁]
  refine rebrConj_ctx' _ _ _ ?_ ?_ _ _
  · simp only [Word.braids] at hp ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hp]
  · simp only [Word.braids] at hq ⊢
    simp only [Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, hq]

set_option linter.unusedSimpArgs false in
/-- The same for the inverse atoms `(icW' …).symm`. -/
theorem xL_rfA3_1_icW'_nest₃_symm (P₁ P₂ P₃ : Obj B) {a a' b b' x₀ y₀ : Obj B} (u : Word a a') (v : Word b b')
    (pre : Word x₀ (((P₁.tensor (P₂.tensor P₃)).tensor a).tensor b))
    (post : Word (((P₁.tensor (P₂.tensor P₃)).tensor a').tensor b') y₀)
    (pre' : Word x₀ ((P₁.tensor (P₂.tensor (P₃.tensor a))).tensor b))
    (post' : Word ((P₁.tensor (P₂.tensor (P₃.tensor a'))).tensor b') y₀)
    (hp : pre'.braids = pre.braids) (hq : post'.braids = post.braids) {x y : Word x₀ y₀}
    (h₁ : x.braids = (pre.comp ((icTgt (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v).comp post)).braids)
    (h₂ : (pre.comp ((icSrc (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v).comp post)).braids = y.braids)
    (h₁' : x.braids = (pre'.comp ((icTgt (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post')).braids)
    (h₂' : (pre'.comp ((icSrc (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).comp post')).braids = y.braids) :
    rebrConj x y (ctxIso pre (icW' (Word.whiskerL (P₁.tensor (P₂.tensor P₃)) u) v).symm post) h₁ h₂ =
      rebrConj x y (ctxIso pre' (icW' (Word.whiskerL P₁ (Word.whiskerL P₂ (Word.whiskerL P₃ u))) v).symm post') h₁' h₂' := by
  have E := congrArg Iso.symm
    (xL_rfA3_1_icW'_nest₃ P₁ P₂ P₃ u v pre post pre' post' hp hq (x := y) (y := x) h₂.symm h₁.symm h₂'.symm h₁'.symm)
  simpa only [rebrConj_symm, ctxIso_symm] using E

end TwoDualizableData

end Cattrace
