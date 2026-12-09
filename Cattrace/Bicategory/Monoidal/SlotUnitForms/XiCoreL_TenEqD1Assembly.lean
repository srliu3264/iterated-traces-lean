import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD1Segments2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD1Canon

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD1Assembly`: `tenStrandBraidCompatD1` as its 8 `rebrConj` segments (the assembly of the segment lemmas)

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (G3's TmplB4Eq method: a450e's `gen_g4segs.py`), from
`TenStrandD1.lean` (`tenStrandBraidCompatD1 Y₁ … Y₁₀`, 33 steps, 8 atoms). The 8 segment lemmas `xL_tenEqD1_g_seg<k> : U_a ≪≫ (U_b ≪≫ (… ≪≫ R)) = ⟨G_k⟩ ≪≫ R`
have `⟨G_k⟩ = rebrConj M_{k-1} M_k (ctxIso pre_k η_k post_k) (xL_tenEqD1_g_h1_<k> …) (xL_tenEqD1_g_h2_<k> …)`: `M_k` G4's own station words (the word after
segment k's bookkeeping, in G4's bracketing), `pre_k`/`post_k` the clean right-nested context words, `η_k` the atom in G4's own whiskering (`tlW P (trW
(hexSVar₁W …) Q)`, `icW' u v`, …); `xL_tenEqD1_g_canon : tenStrandBraidCompatD1 Y₁ … Y₁₀ = xL_tenEqD1_g_segC1 Y₁ … Y₁₀` is the canonical word-typed form as
nested suffix constants `xL_tenEqD1_g_segC<k>` (whiskers `wlIso`/`wrIso`/`tlW`/`trW`, `α_`/`λ_` as `nb_assocW`/`nb_lunitW`, the `rebr` proofs the named theorems
`xL_tenEqD1_g_br*`), each piece `xL_tenEqD1_g_canonP<j>` a `rfl` with G4's text; the assembly `xL_tenEqD1_g_eq : tenStrandBraidCompatD1 Y₁ … Y₁₀ = ⟨G₁⟩ ≪≫ (⟨G₂⟩
≪≫ (… ≪≫ ⟨G_N⟩))` (module `…Assembly`). Segment proofs: the atom seeded into an opaque context (`xL_tmplB1_eq_g_seed`, `XiCoreL_TmplB1EqHelpers`), the whiskers
absorbed (`rebrConj_wlIso`/`wrIso`, `xL_tmplB1_eq_g_wl_ctx`/`wr_ctx`), the bookkeeping steps to `rebr` and merged, the context cleaned (`rebrConj_ctx'`). Every
braids fact is a named theorem by `simp only` (the ten-strand words are too big for `rfl`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **`tenStrandBraidCompatD1 Y₁ … Y₁₀` as 8 `rebrConj` segments in G4's own whiskering.** -/
theorem xL_tenEqD1_g_eq (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (tenStrandBraidCompatD1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) = ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd110 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆)
    (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))))))) (Word.braid (Obj.atom Y₄)
    (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₁₀)))) (pd122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pd174 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Word.comp (pd1185 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd174 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd110 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))))))) (hexRVar₁W
    (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))) (Word.comp (pd122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd174 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (xL_tenEqD1_g_h1_1
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD1_g_h2_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.comp (pd142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom
    Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₉))))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₂)
    (Obj.atom Y₃)) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₁₀))) (Obj.atom Y₄))) (pd155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pd173 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1271 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1295 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd173 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆)
    (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₉))))) (trW (hexRVar₁W (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃)) (Obj.atom Y₈) (Obj.atom Y₁₀))
    (Obj.atom Y₄))) (Word.comp (pd155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd173 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (xL_tenEqD1_g_h1_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (xL_tenEqD1_g_h2_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (Word.comp (pd1271 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1295 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd163 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.atom Y₇))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁)
    (Obj.atom Y₉)) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)))))) (pd172 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀)))))))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1271 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1350 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1361 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd1330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1271 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pd1295 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd163 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))))) (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.atom Y₇))) (trW (hexSVar₁W (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₂) (Obj.tensor
    (Obj.atom Y₃) (Obj.atom Y₄)))))) (pd172 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqD1_g_h1_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD1_g_h2_3 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1271 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1350 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icSrc (pd1340 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1341 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pd1360 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pd1330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)))))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1418 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1428 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd1410 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd130 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1271 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pd1350 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) (icW' (pd1340 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pd1341 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pd1360 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))
    (xL_tenEqD1_g_h1_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD1_g_h2_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1418 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pd1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1409 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd1427 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))
    (pd1410 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1449 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pd1474 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))))
    (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pd1418 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) (Iso.symm (icW' (pd1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1409 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp
    (pd1427 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1410 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (xL_tenEqD1_g_h1_5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD1_g_h2_5 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1449 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (icTgt (pd1460 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1461 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd1473 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp
    (pd1402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1529 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1517 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd1241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1449 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (Iso.symm (icW'
    (pd1460 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1461 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pd1473 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1402 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (xL_tenEqD1_g_h1_6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD1_g_h2_6 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ ((rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp
    (Word.comp (pd1226 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1227 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (icSrc (pd1516 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))) (pd1528 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pd1491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1517 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1556 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1599 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1517 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1226 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1227 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))))) (icW' (pd1516 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))) (Word.comp (pd1528 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1491 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1517 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (xL_tenEqD1_g_h1_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (xL_tenEqD1_g_h2_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ (rebrConj (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd1556 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (Word.comp (pd1567 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1568 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (icSrc (pd1585 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))) (pd1598 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))) (pd1517 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1556 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1619 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1632 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pd1517 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) (ctxIso (Word.comp (pd1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd1155 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pd1164 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd1148 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1122 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1111 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd198 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd1556 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd1567 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1568 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) (icW'
    (pd1585 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))) (Word.comp (pd1598 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd1517 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀))) (xL_tenEqD1_g_h1_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD1_g_h2_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) := by
  rw [xL_tenEqD1_g_canon, xL_tenEqD1_g_segC1, xL_tenEqD1_g_seg1, xL_tenEqD1_g_segC2, xL_tenEqD1_g_seg2, xL_tenEqD1_g_segC3, xL_tenEqD1_g_seg3,
    xL_tenEqD1_g_segC4, xL_tenEqD1_g_seg4, xL_tenEqD1_g_segC5, xL_tenEqD1_g_seg5, xL_tenEqD1_g_segC6, xL_tenEqD1_g_seg6, xL_tenEqD1_g_segC7, xL_tenEqD1_g_seg7,
    xL_tenEqD1_g_segC8, xL_tenEqD1_g_seg8]


end

end TwoDualizableData

end Cattrace
