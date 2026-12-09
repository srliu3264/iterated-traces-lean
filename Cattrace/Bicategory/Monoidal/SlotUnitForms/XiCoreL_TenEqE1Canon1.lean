import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1Helpers

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1Canon1`: the canonical word-typed form of `tenStrandBraidCompatE1`, piece 1 of 2 (segments 4–7)

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (G3's TmplB4Eq method: a450e's `gen_g4segs.py`), from
`TenStrandE1.lean` (`tenStrandBraidCompatE1 Y₁ … Y₁₀`, 26 steps, 7 atoms). The 7 segment lemmas `xL_tenEqE1_g_seg<k> : U_a ≪≫ (U_b ≪≫ (… ≪≫ R)) = ⟨G_k⟩ ≪≫ R`
have `⟨G_k⟩ = rebrConj M_{k-1} M_k (ctxIso pre_k η_k post_k) (xL_tenEqE1_g_h1_<k> …) (xL_tenEqE1_g_h2_<k> …)`: `M_k` G4's own station words (the word after
segment k's bookkeeping, in G4's bracketing), `pre_k`/`post_k` the clean right-nested context words, `η_k` the atom in G4's own whiskering (`tlW P (trW
(hexSVar₁W …) Q)`, `icW' u v`, …); `xL_tenEqE1_g_canon : tenStrandBraidCompatE1 Y₁ … Y₁₀ = xL_tenEqE1_g_segC1 Y₁ … Y₁₀` is the canonical word-typed form as
nested suffix constants `xL_tenEqE1_g_segC<k>` (whiskers `wlIso`/`wrIso`/`tlW`/`trW`, `α_`/`λ_` as `nb_assocW`/`nb_lunitW`, the `rebr` proofs the named theorems
`xL_tenEqE1_g_br*`), each piece `xL_tenEqE1_g_canonP<j>` a `rfl` with G4's text; the assembly `xL_tenEqE1_g_eq : tenStrandBraidCompatE1 Y₁ … Y₁₀ = ⟨G₁⟩ ≪≫ (⟨G₂⟩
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

/-- The word-typed suffix of `tenStrandBraidCompatE1 Y₁ … Y₁₀` from segment 7 on. -/
def xL_tenEqE1_g_segC7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL
    (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Word.whiskerR (wR₁Tgt (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆)
    (Obj.atom Y₇))) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀)))) (pe1503 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).eval ≅ ((Word.comp (pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).eval := ((wrIso (wlIso (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (wrIso (tlW (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (trW (Iso.symm (hexRVar₁W (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)) (Obj.tensor (Obj.atom
    Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.atom Y₇))) (Obj.atom Y₈))) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀)))) (pe1503 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe1478
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ (wrIso (rebr (pe1507 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE1_g_br25 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))

/-- The word-typed suffix of `tenStrandBraidCompatE1 Y₁ … Y₁₀` from segment 6 on. -/
def xL_tenEqE1_g_segC6 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (Word.comp (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀)) (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).eval ≅
    ((Word.comp (pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).eval := ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wrIso (wlIso (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (Iso.symm (icW' (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) ≪≫ ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wrIso (rebr (Word.comp
    (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1448 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1477 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE1_g_br20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))) ≪≫ ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (nb_assocW (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe1477 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) ≪≫ ((Iso.symm
    (nb_assocW (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1478 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) ≪≫ ((wrIso (rebr (pe1479 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1504 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE1_g_br23 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ≪≫ (xL_tenEqE1_g_segC7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀))))))

/-- The word-typed suffix of `tenStrandBraidCompatE1 Y₁ … Y₁₀` from segment 5 on. -/
def xL_tenEqE1_g_segC5 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (icTgt (pe1366 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).eval ≅
    ((Word.comp (pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).eval := ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (wlIso (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso
    (Iso.symm (icW' (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (pe1335 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) ≪≫ ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pe1142 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1408 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE1_g_br15 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))
    ≪≫ ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (nb_assocW (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) ≪≫ ((wlIso (Word.comp
    (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Iso.symm (nb_assocW (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1408 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((wlIso (Word.comp (pe1343 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wrIso (rebr (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1445 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE1_g_br18 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) ≪≫ (xL_tenEqE1_g_segC6 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))

/-- The word-typed suffix of `tenStrandBraidCompatE1 Y₁ … Y₁₀` from segment 4 on. -/
def xL_tenEqE1_g_segC4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.whiskerL
    (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Word.whiskerR (wS₁Tgt (Obj.atom Y₃) (Obj.atom Y₄) (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.atom
    Y₇)))) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀))))) (pe1359 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe1336 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).eval ≅ ((Word.comp (pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).eval := ((wrIso (wlIso (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (tlW (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (trW (Iso.symm (hexSVar₁W
    (Obj.atom Y₃) (Obj.atom Y₄) (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.atom Y₇))))) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉)
    (Obj.atom Y₁₀))))) (pe1359 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1336 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) ≪≫
    ((wlIso (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Iso.symm
    (nb_assocW (pe1131 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((wlIso (Word.comp
    (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (wlIso (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (wrIso (rebr (Word.comp
    (pe1131 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1386 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (xL_tenEqE1_g_br13 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) ≪≫ (xL_tenEqE1_g_segC5 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀))))

set_option maxHeartbeats 4000000 in
/-- Steps 11–25 of `tenStrandBraidCompatE1 Y₁ … Y₁₀` (G4's text) are the suffix constant `xL_tenEqE1_g_segC4`, definitionally. -/
theorem xL_tenEqE1_g_canonP2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((whiskerRightIso (whiskerLeftIso (Word.eval (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (whiskerRightIso (tlIso (Obj.eval (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (trIso (hexSVar₁ (Obj.eval (Obj.atom Y₃)) (Obj.eval (Obj.atom Y₄)) (Obj.eval
    (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.atom Y₇))))).symm (Obj.eval (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀))))))
    (Word.eval (pe1359 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.eval (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1336 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso
    (Word.eval (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (α_ (Word.eval (pe1131 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.eval (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).symm)) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (rebr (Word.comp (pe1131 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))
    (Word.eval (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (whiskerLeftIso (Word.eval (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (blockInterchange (Word.eval (pe1366 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).symm (Word.eval (pe1385 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.eval (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval
    (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (whiskerRightIso (rebr (Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.eval (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp
    (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerLeftIso (Word.eval (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (α_
    (Word.eval (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (α_ (Word.eval (pe1142
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).symm) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))) (whiskerRightIso (rebr (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe1436 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1445 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.eval (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerRightIso
    (whiskerLeftIso (Word.eval (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (blockInterchange (Word.eval (pe1429 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    (Word.eval (pe1367 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).symm (Word.eval (pe1444 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.eval (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (whiskerRightIso (rebr (Word.comp (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1448 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp
    (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1477 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.eval (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((whiskerLeftIso (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))
    (α_ (Word.eval (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1477 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (Word.comp (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe1335 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) ≪≫ ((α_ (Word.eval (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1370 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀))) (Word.eval (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).symm ≪≫ ((whiskerRightIso (rebr
    (pe1479 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1504 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.eval (pe1478 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) ≪≫ ((whiskerRightIso (whiskerLeftIso (Word.eval (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (whiskerRightIso (tlIso (Obj.eval
    (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (trIso (hexRVar₁ (Obj.eval (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))) (Obj.eval (Obj.tensor (Obj.atom Y₅)
    (Obj.tensor (Obj.atom Y₆) (Obj.atom Y₇)))) (Obj.eval (Obj.atom Y₈))).symm (Obj.eval (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀))))) (Word.eval (pe1503 Y₁ Y₂ Y₃
    Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) (Word.eval (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) ≪≫ (whiskerRightIso (rebr (pe1507 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1531 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.eval (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))))))))))) : ((Word.comp (Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (Word.whiskerL (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Word.whiskerR (wS₁Tgt (Obj.atom Y₃) (Obj.atom Y₄) (Obj.tensor (Obj.atom Y₅)
    (Obj.tensor (Obj.atom Y₆) (Obj.atom Y₇)))) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₉) (Obj.atom Y₁₀))))) (pe1359 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))
    (Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1336 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).eval ≅ ((Word.comp (pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe1478 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).eval) = (xL_tenEqE1_g_segC4 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) := rfl


end

end TwoDualizableData

end Cattrace
