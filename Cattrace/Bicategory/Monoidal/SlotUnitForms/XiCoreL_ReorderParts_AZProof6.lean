import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiIcCongrTools

/-! # `XiCoreL_ReorderParts_AZProof6`: the block re-nesting of `B1` (G2 aed0, for `xL_reorderParts_AZ`)

The slot's `B1` is the interchange `icW' (1|2|⟦3▷4⟧) (5|6|7|G1)`: the passive strands `5 6 7` sit in the RIGHT block, nested
letter by letter. The core (`xL_reorderIC` after the hexagon `HR` of `G2a^Z`) has the same interchange as `icW' (1|2|(⟦3▷4⟧ ▷ Zb)) G1`
with `Zb = 5 (6 7)` in the LEFT block. The three lemmas below move the inert strands across, one nesting level at a time, in any
context: level 3 (`xL_rpAZp_br3`, no outer whiskers) by `rebrConj_icW'_congr_right` (the right block re-nested by associators),
`rebrConj_icW'_post_free_right` / `_pre_free_right` (the associators into the context) and `rebrConj_icW'_shift_inert` (the inert
`Zb` into the left block); levels 2 and 1 (`xL_rpAZp_br2`, `xL_rpAZp_br1`) by `rebrConj_icW'_rest_left` (the whisker `X₂`, `X₁` out
of the blocks), `rebrConj_tlW_under` (the lower level lifted) and `rebrConj_icW'_rest_left` backwards. The resulting contexts
`xL_rpAZp_P<k>`, `xL_rpAZp_Q<k>` are the associator words these laws produce. No `sorry`; axioms: standard + `sorryAx` via `rebr`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u}

/-- `G1 = ⟦8▷9⟧` on the strands `8 9 10` (three letters). -/
abbrev xL_rpAZp_g1 (X₈ X₉ X₁₀ : Obj B) : Word (X₈.tensor (X₉.tensor X₁₀)) (X₉.tensor (X₈.tensor X₁₀)) :=
  ((Word.assocInv X₈ X₉ X₁₀).comp (Word.whiskerR (Word.braid X₈ X₉) X₁₀)).comp (Word.assoc X₉ X₈ X₁₀)

/-- The right block of `B1`: `G1` under the strands `5 6 7`, letter by letter. -/
abbrev xL_rpAZp_v5 (X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : Word (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀))))) :=
  ((Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assocInv X₈ X₉ X₁₀)))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.whiskerR (Word.braid X₈ X₉) X₁₀))))).comp
    (Word.whiskerL X₅ (Word.whiskerL X₆ (Word.whiskerL X₇ (Word.assoc X₉ X₈ X₁₀))))

/-- Re-nesting `5 (6 (7 t))` to `(5 (6 7)) t`. -/
abbrev xL_rpAZp_nC (X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : Word (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))) ((X₅.tensor (X₆.tensor X₇)).tensor (X₈.tensor (X₉.tensor X₁₀))) :=
  (Word.whiskerL X₅ (Word.assocInv X₆ X₇ (X₈.tensor (X₉.tensor X₁₀)))).comp (Word.assocInv X₅ (X₆.tensor X₇) (X₈.tensor (X₉.tensor X₁₀)))

/-- Re-nesting `(5 (6 7)) t'` to `5 (6 (7 t'))`. -/
abbrev xL_rpAZp_nC' (X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : Word ((X₅.tensor (X₆.tensor X₇)).tensor (X₉.tensor (X₈.tensor X₁₀))) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀))))) :=
  (Word.assoc X₅ (X₆.tensor X₇) (X₉.tensor (X₈.tensor X₁₀))).comp (Word.whiskerL X₅ (Word.assoc X₆ X₇ (X₉.tensor (X₈.tensor X₁₀))))

/-- The right block of `B1` re-nested: `G1` under the block `Zb`, between the re-nesting associators. -/
abbrev xL_rpAZp_v5' (X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : Word (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀))))) :=
  ((xL_rpAZp_nC X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (xL_rpAZp_g1 X₈ X₉ X₁₀))).comp (xL_rpAZp_nC' X₅ X₆ X₇ X₈ X₉ X₁₀)

/-- Level 3 contexts. -/
abbrev xL_rpAZp_P3 {a : Obj B} (X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (pre : Word a ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) : Word a (((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))).tensor (X₈.tensor (X₉.tensor X₁₀))) :=
  (pre.comp (Word.whiskerL (X₃.tensor X₄) (xL_rpAZp_nC X₅ X₆ X₇ X₈ X₉ X₁₀))).comp (Word.assocInv (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀)))

abbrev xL_rpAZp_Q3 {b : Obj B} (X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (post : Word ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))) b) : Word (((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))).tensor (X₉.tensor (X₈.tensor X₁₀))) b :=
  (Word.assoc (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL (X₄.tensor X₃) (xL_rpAZp_nC' X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)

/-- Level 2 contexts. -/
abbrev xL_rpAZp_P2 {a : Obj B} (X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (pre : Word a ((X₂.tensor (X₃.tensor X₄)).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) : Word a ((X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))).tensor (X₈.tensor (X₉.tensor X₁₀))) :=
  ((pre.comp (Word.assoc X₂ (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₂ (xL_rpAZp_P3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (Word.id _)))).comp (Word.assocInv X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀)))

abbrev xL_rpAZp_Q2 {b : Obj B} (X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (post : Word ((X₂.tensor (X₄.tensor X₃)).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))) b) : Word ((X₂.tensor ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇)))).tensor (X₉.tensor (X₈.tensor X₁₀))) b :=
  (Word.assoc X₂ ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₂ (xL_rpAZp_Q3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (Word.id _))).comp ((Word.assocInv X₂ (X₄.tensor X₃) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp post))

/-- Level 1 contexts. -/
abbrev xL_rpAZp_P1 {a : Obj B} (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (pre : Word a ((X₁.tensor (X₂.tensor (X₃.tensor X₄))).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) : Word a ((X₁.tensor (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))))).tensor (X₈.tensor (X₉.tensor X₁₀))) :=
  ((pre.comp (Word.assoc X₁ (X₂.tensor (X₃.tensor X₄)) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (xL_rpAZp_P2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (Word.id _)))).comp (Word.assocInv X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀)))

abbrev xL_rpAZp_Q1 {b : Obj B} (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (post : Word ((X₁.tensor (X₂.tensor (X₄.tensor X₃))).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))) b) : Word ((X₁.tensor (X₂.tensor ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))))).tensor (X₉.tensor (X₈.tensor X₁₀))) b :=
  (Word.assoc X₁ (X₂.tensor ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀))).comp ((Word.whiskerL X₁ (xL_rpAZp_Q2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (Word.id _))).comp ((Word.assocInv X₁ (X₂.tensor (X₄.tensor X₃)) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp post))

end Words

section Bridge

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a b : Obj B}

set_option linter.unusedSimpArgs false in
/-- **Level 3**: the interchange of `⟦3▷4⟧` with `G1` under `5 6 7` is the interchange of `⟦3▷4⟧ ▷ Zb` with `G1`, in the context moved
across the re-nesting associators. -/
theorem xL_rpAZp_br3 (X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (pre : Word a ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) (post : Word ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))) b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)).braids = C.braids)
    (k₁ : A.braids = ((xL_rpAZp_P3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp ((icSrc (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_Q3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post))).braids)
    (k₂ : ((xL_rpAZp_P3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp ((icTgt (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_Q3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)) post) h₁ h₂ =
      rebrConj A C (ctxIso (xL_rpAZp_P3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre) (icW' (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_Q3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post)) k₁ k₂ := by
  rw [rebrConj_icW'_congr_right pre (Word.braid X₃ X₄) (v' := (xL_rpAZp_v5' X₅ X₆ X₇ X₈ X₉ X₁₀)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) post h₁ h₂ (h₁.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) (Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₂),
    rebrConj_icW'_post_free_right pre (Word.braid X₃ X₄) ((xL_rpAZp_nC X₅ X₆ X₇ X₈ X₉ X₁₀).comp (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (xL_rpAZp_g1 X₈ X₉ X₁₀))) (xL_rpAZp_nC' X₅ X₆ X₇ X₈ X₉ X₁₀) post rfl rfl _ _,
    rebrConj_icW'_pre_free_right pre (Word.braid X₃ X₄) (xL_rpAZp_nC X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (xL_rpAZp_g1 X₈ X₉ X₁₀)) ((Word.whiskerL (X₄.tensor X₃) (xL_rpAZp_nC' X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post) rfl rfl _ _,
    rebrConj_ctx' (icW' (Word.braid X₃ X₄) (Word.whiskerL (X₅.tensor (X₆.tensor X₇)) (xL_rpAZp_g1 X₈ X₉ X₁₀))) ((xL_rpAZp_P3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp (Word.assoc (X₃.tensor X₄) (X₅.tensor (X₆.tensor X₇)) (X₈.tensor (X₉.tensor X₁₀))))
      ((Word.assocInv (X₄.tensor X₃) (X₅.tensor (X₆.tensor X₇)) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_Q3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    ← rebrConj_icW'_shift_inert (X₅.tensor (X₆.tensor X₇)) (xL_rpAZp_P3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre) (Word.braid X₃ X₄) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_Q3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) k₁ k₂]

set_option linter.unusedSimpArgs false in
/-- **Level 2**: the same under the whisker `X₂` (`rebrConj_icW'_rest_left` out, `xL_rpAZp_br3` lifted by `rebrConj_tlW_under`,
`rebrConj_icW'_rest_left` back in). -/
theorem xL_rpAZp_br2 (X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (pre : Word a ((X₂.tensor (X₃.tensor X₄)).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) (post : Word ((X₂.tensor (X₄.tensor X₃)).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))) b) {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)).braids = C.braids)
    (k₁ : A.braids = ((xL_rpAZp_P2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp ((icSrc (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇)))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_Q2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post))).braids)
    (k₂ : ((xL_rpAZp_P2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp ((icTgt (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇)))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_Q2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)) post) h₁ h₂ =
      rebrConj A C (ctxIso (xL_rpAZp_P2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre) (icW' (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇)))) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_Q2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post)) k₁ k₂ := by
  rw [rebrConj_icW'_rest_left X₂ pre (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀) post (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₁ h₂ (h₁.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) (Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₂),
    rebrConj_ctx' (tlW X₂ (icW' (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀))) ((pre.comp (Word.assoc X₂ (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₂ (Word.id ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))))
      ((Word.whiskerL X₂ (Word.id ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.assocInv X₂ (X₄.tensor X₃) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_tlW_under X₂ (xL_rpAZp_br3 X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (Word.id _) (Word.id _) (A := (Word.id _).comp ((icSrc (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp (Word.id _)))
      (C := (Word.id _).comp ((icTgt (Word.braid X₃ X₄) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp (Word.id _))) rfl rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      (pre.comp (Word.assoc X₂ (X₃.tensor X₄) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) ((Word.assocInv X₂ (X₄.tensor X₃) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp post) _ _ (h₁.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) (Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₂),
    rebrConj_ctx' (tlW X₂ (icW' (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (xL_rpAZp_g1 X₈ X₉ X₁₀))) ((xL_rpAZp_P2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp (Word.assoc X₂ ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇))) (X₈.tensor (X₉.tensor X₁₀))))
      ((Word.assocInv X₂ ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇))) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_Q2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    ← rebrConj_icW'_rest_left X₂ (xL_rpAZp_P2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre) (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_Q2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) k₁ k₂]

set_option linter.unusedSimpArgs false in
/-- **Level 1**: the same under the whiskers `X₁ X₂`: the slot's `B1` as the core's interchange of `1|2|(⟦3▷4⟧ ▷ Zb)` with `G1`. -/
theorem xL_rpAZp_br1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) (pre : Word a ((X₁.tensor (X₂.tensor (X₃.tensor X₄))).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) (post : Word ((X₁.tensor (X₂.tensor (X₄.tensor X₃))).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))) b)
    {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((icSrc (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ X₄))) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)).braids)
    (h₂ : (pre.comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ X₄))) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp post)).braids = C.braids)
    (k₁ : A.braids = ((xL_rpAZp_P1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp ((icSrc (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_Q1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post))).braids)
    (k₂ : ((xL_rpAZp_P1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp ((icTgt (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))))) (xL_rpAZp_g1 X₈ X₉ X₁₀)).comp (xL_rpAZp_Q1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (icW' (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.braid X₃ X₄))) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)) post) h₁ h₂ =
      rebrConj A C (ctxIso (xL_rpAZp_P1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre) (icW' (Word.whiskerL X₁ (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇))))) (xL_rpAZp_g1 X₈ X₉ X₁₀)) (xL_rpAZp_Q1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post)) k₁ k₂ := by
  rw [rebrConj_icW'_rest_left X₁ pre (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀) post (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₁ h₂ (h₁.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) (Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₂),
    rebrConj_ctx' (tlW X₁ (icW' (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀))) ((pre.comp (Word.assoc X₁ (X₂.tensor (X₃.tensor X₄)) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))).comp (Word.whiskerL X₁ (Word.id ((X₂.tensor (X₃.tensor X₄)).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀)))))))))
      ((Word.whiskerL X₁ (Word.id ((X₂.tensor (X₄.tensor X₃)).tensor (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))))).comp ((Word.assocInv X₁ (X₂.tensor (X₄.tensor X₃)) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    rebrConj_tlW_under X₁ (xL_rpAZp_br2 X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ (Word.id _) (Word.id _) (A := (Word.id _).comp ((icSrc (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp (Word.id _)))
      (C := (Word.id _).comp ((icTgt (Word.whiskerL X₂ (Word.braid X₃ X₄)) (xL_rpAZp_v5 X₅ X₆ X₇ X₈ X₉ X₁₀)).comp (Word.id _))) rfl rfl (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]))
      (pre.comp (Word.assoc X₁ (X₂.tensor (X₃.tensor X₄)) (X₅.tensor (X₆.tensor (X₇.tensor (X₈.tensor (X₉.tensor X₁₀))))))) ((Word.assocInv X₁ (X₂.tensor (X₄.tensor X₃)) (X₅.tensor (X₆.tensor (X₇.tensor (X₉.tensor (X₈.tensor X₁₀)))))).comp post) _ _ (h₁.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])) (Eq.trans (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) h₂),
    rebrConj_ctx' (tlW X₁ (icW' (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇)))) (xL_rpAZp_g1 X₈ X₉ X₁₀))) ((xL_rpAZp_P1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre).comp (Word.assoc X₁ (X₂.tensor ((X₃.tensor X₄).tensor (X₅.tensor (X₆.tensor X₇)))) (X₈.tensor (X₉.tensor X₁₀))))
      ((Word.assocInv X₁ (X₂.tensor ((X₄.tensor X₃).tensor (X₅.tensor (X₆.tensor X₇)))) (X₉.tensor (X₈.tensor X₁₀))).comp (xL_rpAZp_Q1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]),
    ← rebrConj_icW'_rest_left X₁ (xL_rpAZp_P1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ pre) (Word.whiskerL X₂ (Word.whiskerR (Word.braid X₃ X₄) (X₅.tensor (X₆.tensor X₇)))) (xL_rpAZp_g1 X₈ X₉ X₁₀) (xL_rpAZp_Q1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ post) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) k₁ k₂]

end Bridge

end TwoDualizableData

end Cattrace
