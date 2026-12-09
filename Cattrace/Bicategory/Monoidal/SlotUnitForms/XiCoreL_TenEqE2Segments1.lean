import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Helpers

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE2Segments1`: segments 1–4 of `tenStrandBraidCompatE2`

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (G3's TmplB4Eq method: a450e's `gen_g4segs.py`), from
`TenStrandE2.lean` (`tenStrandBraidCompatE2 Y₁ … Y₁₀`, 31 steps, 7 atoms). The 7 segment lemmas `xL_tenEqE2_g_seg<k> : U_a ≪≫ (U_b ≪≫ (… ≪≫ R)) = ⟨G_k⟩ ≪≫ R`
have `⟨G_k⟩ = rebrConj M_{k-1} M_k (ctxIso pre_k η_k post_k) (xL_tenEqE2_g_h1_<k> …) (xL_tenEqE2_g_h2_<k> …)`: `M_k` G4's own station words (the word after
segment k's bookkeeping, in G4's bracketing), `pre_k`/`post_k` the clean right-nested context words, `η_k` the atom in G4's own whiskering (`tlW P (trW
(hexSVar₁W …) Q)`, `icW' u v`, …); `xL_tenEqE2_g_canon : tenStrandBraidCompatE2 Y₁ … Y₁₀ = xL_tenEqE2_g_segC1 Y₁ … Y₁₀` is the canonical word-typed form as
nested suffix constants `xL_tenEqE2_g_segC<k>` (whiskers `wlIso`/`wrIso`/`tlW`/`trW`, `α_`/`λ_` as `nb_assocW`/`nb_lunitW`, the `rebr` proofs the named theorems
`xL_tenEqE2_g_br*`), each piece `xL_tenEqE2_g_canonP<j>` a `rfl` with G4's text; the assembly `xL_tenEqE2_g_eq : tenStrandBraidCompatE2 Y₁ … Y₁₀ = ⟨G₁⟩ ≪≫ (⟨G₂⟩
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


/-! Segment 1: steps 0–6, the atom at step 2 (`(Iso.symm (icW' (Word.comp (pe22 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe27…`). -/
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h1_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe211 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pe216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe242 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))))).braids = ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))).comp ((icTgt (Word.comp (pe22 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe27 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.assocInv (Obj.atom Y₃)
    (Obj.atom Y₁₀) (Obj.atom Y₄)) (pe28 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).comp (Word.comp (Word.comp (pe2231 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2240 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h2_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))).comp ((icSrc (Word.comp (pe22 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe27 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.assocInv (Obj.atom Y₃)
    (Obj.atom Y₁₀) (Obj.atom Y₄)) (pe28 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).comp (Word.comp (Word.comp (pe2231 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2240 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2296 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem xL_tenEqE2_g_seg1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {Z : _ ⟶ _} (R : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2296 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))))).eval ≅ Z) : ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (wlIso (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW (Word.comp (pe211 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (pe242 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) ≪≫ ((wlIso
    (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (wrIso (rebr (pe2217 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (xL_tenEqE2_g_br1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫
    ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (wlIso (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (Iso.symm (icW' (Word.comp (pe22 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe27 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄)) (pe28 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.comp (pe2231
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)))))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2244 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2271 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_br3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (wlIso (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (nb_assocW (pe2262 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2265 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2270
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pe2262 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2262 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2296 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_br6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))) ≪≫ R))))))) = (rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe211 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe216 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe242 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))))))))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2296 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (ctxIso (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Iso.symm (icW' (Word.comp (pe22 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe27 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (Word.comp (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄)) (pe28 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.comp (Word.comp (pe2231 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))
    (xL_tenEqE2_g_h1_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_h2_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ R := by
  conv_lhs => rw [xL_tmplB1_eq_g_seed (Iso.symm (icW' (Word.comp (pe22 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe27 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp
      (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄)) (pe28 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))]
  conv_lhs => simp only [nb_assocW_eq_rebr, nb_lunitW_eq_rebr, nb_runitW_eq_rebr, rebr_symm, nb_wlIso_symm, nb_wrIso_symm, Iso.symm_symm_eq, nb_rebr_wl,
      nb_rebr_wr, nb_rebr_tl, nb_rebr_tr, rebrConj_wlIso, rebrConj_wrIso, xL_tmplB1_eq_g_wl_ctx, xL_tmplB1_eq_g_wr_ctx, rebr_trans, rebrConj_trans_rebr,
      rebr_trans_rebrConj, xL_tmplB1_eq_g_rebr_trans_assoc, rebrConj_trans_rebr_assoc, rebr_trans_rebrConj_assoc]
  conv_lhs => unfold xL_tmplB1_eq_g_ctx
  rw [rebrConj_ctx' _ (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2105 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Word.comp (Word.comp (pe2231 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe2240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe279 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) ?_ ?_]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]


/-! Segment 2: steps 7–9, the atom at step 7 (`(tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (…`). -/
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h1_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor
    (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (wS₁Tgt (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀))) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))).braids = ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (wS₁Tgt (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀))).comp
    (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids :=
    by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h2_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor
    (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (Word.braid (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₁₀))).comp (Word.comp (Word.comp
    (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = ((Word.comp (pe2216 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2327 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem xL_tenEqE2_g_seg2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {Z : _ ⟶ _} (R : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2327 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)))))))).eval ≅ Z) : ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (wrIso (wlIso (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wrIso (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (Iso.symm
    (hexSVar₁W (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))
    (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW
    (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2314 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2314 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2327 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE2_g_br9 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫ R))) = (rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor
    (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (wS₁Tgt (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀))) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2327 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (ctxIso (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (tlW
    (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉)
    (Obj.atom Y₂))))))) (Iso.symm (hexSVar₁W (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))) (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (xL_tenEqE2_g_h1_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_h2_2 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ R := by
  conv_lhs => rw [xL_tmplB1_eq_g_seed (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor
      (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₂))))))) (Iso.symm (hexSVar₁W (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀))))]
  conv_lhs => simp only [nb_assocW_eq_rebr, nb_lunitW_eq_rebr, nb_runitW_eq_rebr, rebr_symm, nb_wlIso_symm, nb_wrIso_symm, Iso.symm_symm_eq, nb_rebr_wl,
      nb_rebr_wr, nb_rebr_tl, nb_rebr_tr, rebrConj_wlIso, rebrConj_wrIso, xL_tmplB1_eq_g_wl_ctx, xL_tmplB1_eq_g_wr_ctx, rebr_trans, rebrConj_trans_rebr,
      rebr_trans_rebrConj, xL_tmplB1_eq_g_rebr_trans_assoc, rebrConj_trans_rebr_assoc, rebr_trans_rebrConj_assoc]
  conv_lhs => unfold xL_tmplB1_eq_g_ctx
  rw [rebrConj_ctx' _ (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2126 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2283 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2284 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ?_ ?_]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]


/-! Segment 3: steps 10–14, the atom at step 10 (`(Iso.symm (icW' (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ …`). -/
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h1_3 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).braids
    = ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp
    ((icTgt (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h2_3 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((icSrc (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp
    (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids =
    ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem xL_tenEqE2_g_seg3 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {Z : _ ⟶ _} (R : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2403 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).eval ≅ Z) : ((wlIso (pe2216 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (wlIso (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (Iso.symm (icW' (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))
    (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr
    (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2330 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2355 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2375 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE2_g_br11 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (wlIso (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (nb_assocW (pe2355 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2355 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso
    (rebr (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2355 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_br14
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫ R))))) = (rebrConj
    (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (icTgt (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pe2403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (ctxIso (Word.comp
    (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))) (Iso.symm (icW'
    (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (xL_tenEqE2_g_h1_3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_h2_3 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ R := by
  conv_lhs => rw [xL_tmplB1_eq_g_seed (Iso.symm (icW' (pe2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2311 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))]
  conv_lhs => simp only [nb_assocW_eq_rebr, nb_lunitW_eq_rebr, nb_runitW_eq_rebr, rebr_symm, nb_wlIso_symm, nb_wrIso_symm, Iso.symm_symm_eq, nb_rebr_wl,
      nb_rebr_wr, nb_rebr_tl, nb_rebr_tr, rebrConj_wlIso, rebrConj_wrIso, xL_tmplB1_eq_g_wl_ctx, xL_tmplB1_eq_g_wr_ctx, rebr_trans, rebrConj_trans_rebr,
      rebr_trans_rebrConj, xL_tmplB1_eq_g_rebr_trans_assoc, rebrConj_trans_rebr_assoc, rebr_trans_rebrConj_assoc]
  conv_lhs => unfold xL_tmplB1_eq_g_ctx
  rw [rebrConj_ctx' _ (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2150 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2324 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))) (Word.comp (Word.comp (pe2287 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2294 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ?_
    ?_]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]


/-! Segment 4: steps 15–17, the atom at step 15 (`(tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (…`). -/
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h1_4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2386 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇)
    (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₂)))))) (wR₁Tgt (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀))) (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).braids = ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pe2386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₂)))))) (wR₁Tgt (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀))).comp
    (Word.comp (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids :=
    by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE2_g_h2_4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom
    Y₈) (Obj.atom Y₂)))))) (Word.braid (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀)))).comp (Word.comp (pe2402 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2425 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2437 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem xL_tenEqE2_g_seg4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {Z : _ ⟶ _} (R : ((Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2425 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2437 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).eval ≅ Z) : ((wlIso (pe2216 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (wrIso (wlIso (pe2386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₂)))))) (Iso.symm (hexRVar₁W (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₉) (Obj.atom
    Y₁₀)))) (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫
    ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm
    (nb_assocW (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2417 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) ≪≫ ((wlIso (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pe2180 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2417 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2425 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2437 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE2_g_br17 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))) ≪≫ R))) = (rebrConj (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2386 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom
    Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₂)))))) (wR₁Tgt (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀))) (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe2425 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2437 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))
    (ctxIso (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆)
    (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₂)))))) (Iso.symm (hexRVar₁W (Obj.tensor (Obj.atom Y₃) (Obj.atom
    Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀)))) (Word.comp (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (xL_tenEqE2_g_h1_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE2_g_h2_4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ R := by
  conv_lhs => rw [xL_tmplB1_eq_g_seed (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₇) (Obj.tensor
      (Obj.atom Y₈) (Obj.atom Y₂)))))) (Iso.symm (hexRVar₁W (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.atom Y₉) (Obj.atom Y₁₀))))]
  conv_lhs => simp only [nb_assocW_eq_rebr, nb_lunitW_eq_rebr, nb_runitW_eq_rebr, rebr_symm, nb_wlIso_symm, nb_wrIso_symm, Iso.symm_symm_eq, nb_rebr_wl,
      nb_rebr_wr, nb_rebr_tl, nb_rebr_tr, rebrConj_wlIso, rebrConj_wrIso, xL_tmplB1_eq_g_wl_ctx, xL_tmplB1_eq_g_wr_ctx, rebr_trans, rebrConj_trans_rebr,
      rebr_trans_rebrConj, xL_tmplB1_eq_g_rebr_trans_assoc, rebrConj_trans_rebr_assoc, rebr_trans_rebrConj_assoc]
  conv_lhs => unfold xL_tmplB1_eq_g_ctx
  rw [rebrConj_ctx' _ (Word.comp (pe2216 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2191 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2180 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe2167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) (Word.comp (pe2402 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe2375 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe2272 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) ?_ ?_]
  all_goals simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]


end

end TwoDualizableData

end Cattrace
