import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TenStrandE1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.NbBetaWords
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_TmplB1EqHelpers

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE1Helpers`: the braids of G4's `rebr` steps of `tenStrandBraidCompatE1`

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


/-! ### The braids of G4's `rebr` steps -/

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((pe1185 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).braids = ((Word.comp (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe1225 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br4 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((pe1231 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).braids = ((Word.comp (pe1255 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe1276 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((pe1281 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).braids = ((Word.comp (pe1307 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe1331 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br10 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((pe1337 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).braids = ((Word.comp (pe1343 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe1360 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br13 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe1131 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1208 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).braids = ((Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1386 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br15 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe1376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).braids = ((Word.comp (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1420 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br18 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe1142 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1408 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).braids = ((Word.comp (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1445 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br20 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe1436 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1448 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).braids = ((Word.comp (pe1466 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe1477 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br23 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((pe1479 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).braids = ((Word.comp (pe1487 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (pe1504 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE1_g_br25 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((pe1507 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).braids = ((pe1531 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]


end

end TwoDualizableData

end Cattrace
