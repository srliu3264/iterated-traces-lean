import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2Canon2

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2Canon3`: the canonical word-typed form of `tenStrandBraidCompatD2`, piece 3 of 3 (segments 1–2)

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (G3's TmplB4Eq method: a450e's `gen_g4segs.py`), from
`TenStrandD2.lean` (`tenStrandBraidCompatD2 Y₁ … Y₁₀`, 31 steps, 7 atoms). The 7 segment lemmas `xL_tenEqD2_g_seg<k> : U_a ≪≫ (U_b ≪≫ (… ≪≫ R)) = ⟨G_k⟩ ≪≫ R`
have `⟨G_k⟩ = rebrConj M_{k-1} M_k (ctxIso pre_k η_k post_k) (xL_tenEqD2_g_h1_<k> …) (xL_tenEqD2_g_h2_<k> …)`: `M_k` G4's own station words (the word after
segment k's bookkeeping, in G4's bracketing), `pre_k`/`post_k` the clean right-nested context words, `η_k` the atom in G4's own whiskering (`tlW P (trW
(hexSVar₁W …) Q)`, `icW' u v`, …); `xL_tenEqD2_g_canon : tenStrandBraidCompatD2 Y₁ … Y₁₀ = xL_tenEqD2_g_segC1 Y₁ … Y₁₀` is the canonical word-typed form as
nested suffix constants `xL_tenEqD2_g_segC<k>` (whiskers `wlIso`/`wrIso`/`tlW`/`trW`, `α_`/`λ_` as `nb_assocW`/`nb_lunitW`, the `rebr` proofs the named theorems
`xL_tenEqD2_g_br*`), each piece `xL_tenEqD2_g_canonP<j>` a `rfl` with G4's text; the assembly `xL_tenEqD2_g_eq : tenStrandBraidCompatD2 Y₁ … Y₁₀ = ⟨G₁⟩ ≪≫ (⟨G₂⟩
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

/-- The word-typed suffix of `tenStrandBraidCompatD2 Y₁ … Y₁₀` from segment 2 on. -/
def xL_tenEqD2_g_segC2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (Word.whiskerR
    (wS₁Tgt (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀))) (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))).eval ≅ ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2520 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2586 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2470 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2414 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).eval := ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (wlIso (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom
    Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (trW (Iso.symm (hexSVar₁W (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄)
    (Obj.atom Y₈))) (Obj.atom Y₁₀))) (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))))))))) ≪≫ ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (pd2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_g_br6 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) ≪≫ ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pd2335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) ≪≫
    ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso
    (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr
    (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2347 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_g_br8 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))) ≪≫ (xL_tenEqD2_g_segC3 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))

/-- The word-typed suffix of `tenStrandBraidCompatD2 Y₁ … Y₁₀` from segment 1 on. -/
def xL_tenEqD2_g_segC1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd223 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))))).eval ≅ ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2520 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2586 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2470 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2414 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).eval := ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2138
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW (pd223 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) ≪≫ ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso
    (rebr (Word.comp (pd223 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2275 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_g_br1 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫ ((wlIso (pd2249 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (wlIso (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (wlIso (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (trW (Iso.symm (hexSVar₁W (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃)) (Obj.atom Y₈)))
    (Obj.tensor (Obj.atom Y₄) (Obj.atom Y₁₀)))) (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫ ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (wlIso (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm (nb_assocW (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2278 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫ ((wlIso (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso
    (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2186 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wlIso (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp (pd2138
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2278 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2307 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_g_br4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) ≪≫ (xL_tenEqD2_g_segC2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))

set_option maxHeartbeats 4000000 in
/-- Steps 0–8 of `tenStrandBraidCompatD2 Y₁ … Y₁₀` (G4's text, then the suffix constant) are the suffix constant `xL_tenEqD2_g_segC1`, definitionally. -/
theorem xL_tenEqD2_g_canonP1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso
    (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (whiskerLeftIso (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (α_ (Word.eval
    (pd223 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pd240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).symm))))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval
    (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (whiskerLeftIso (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso
    (rebr (Word.comp (pd223 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2275 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval
    (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso
    (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀)) (whiskerRightIso (whiskerLeftIso (Word.eval (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (tlIso (Obj.eval (Obj.tensor (Obj.atom Y₅)
    (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇))))) (trIso (hexSVar₁ (Obj.eval (Obj.atom Y₉)) (Obj.eval (Obj.tensor (Obj.atom Y₂)
    (Obj.atom Y₃))) (Obj.eval (Obj.atom Y₈))).symm (Obj.eval (Obj.tensor (Obj.atom Y₄) (Obj.atom Y₁₀))))) (Word.eval (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))
    (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))
    (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso
    (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (α_ (Word.eval (pd2138 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pd2278 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)))).symm)))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso
    (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2162
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (rebr (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2278 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2307
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫
    ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (whiskerRightIso (whiskerLeftIso (Word.eval (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (tlIso (Obj.eval (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇))))) (trIso (hexSVar₁ (Obj.eval (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))))
    (Obj.eval (Obj.atom Y₄)) (Obj.eval (Obj.atom Y₈))).symm (Obj.eval (Obj.atom Y₁₀)))) (Word.eval (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.eval
    (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso
    (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (rebr (pd2310 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pd2335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (α_ (Word.eval (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (Word.eval (pd2335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))).symm))))) ≪≫ ((whiskerLeftIso (Word.eval (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2186
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerLeftIso (Word.eval (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (rebr (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pd2347 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))) ≪≫ (xL_tenEqD2_g_segC3 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd223 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))))))).eval ≅ ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2520 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2586 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2470 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2414 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).eval) = (xL_tenEqD2_g_segC1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) := rfl


end

end TwoDualizableData

end Cattrace
