import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiC_1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqCAssembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqCAlign1`: the alignment of G4's atoms 1–2 of `tenStrandBraidCompatC` with the generator's factors

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (a8b00's `gen_xl_align.py` method) for `XiCoreL_TenEqC`. For each
factor k: `xL_tenEqC_al_k : rebrConj x y (ctxIso preG ηG postG) h₁ h₂ = rebrConj x y (ctxIso preT ηT postT) …`, G4's atom in its own context (the segment
emitter's form, `XiCoreL_TenEqCAssembly`) equals the generator's factor context (`xL_tenPiC` at `X_i := Obj.atom Y_i`) between the same stations `x y`, by the
generic rewrites of `XiCoreL_AlignTools` (`xLal_tl_split₀…₄`: G4's one `tlW` of the prefix tensor against the generator's nested per-strand `tlW`s;
`xLal_ctx_icW'_rebr_blocks`/`_conj`/`_shift` for the interchanges) and `rebrConj_ctx'`. The braids facts are the named theorems `xL_tenEqC_hp_k`,
`xL_tenEqC_hq_k` (station bookkeeping), `xL_tenEqC_bs_k`, `xL_tenEqC_bt_k` (the whole source/target words), and for interchanges `xL_tenEqC_hu_k`,
`xL_tenEqC_hv_k`, `xL_tenEqC_hL_k`, `xL_tenEqC_hR_k`, `xL_tenEqC_hsL_k`, `xL_tenEqC_hsR_k`; all by `simp only`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedVariables false

noncomputable section

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hp_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc10 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom
    Y₁)) ((((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))).tensor (Obj.atom Y₉)).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₁) ((((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))).tensor (Obj.atom Y₉)).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).braids = ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom
    Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom
    Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉))
    (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp
    ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂)
    ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂)
    ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom
    Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hq_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₁) (((Obj.atom Y₉).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))).comp ((Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₁)) (((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))).comp (Word.comp (pc20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc45 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).braids = ((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom
    Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom
    Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))
    (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂)
    (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈))
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_bs_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc10 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.atom Y₁))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))))
    (Obj.atom Y₉)) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₁₀)))).comp (Word.comp (pc20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc45 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
    Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃)
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃))
    ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.braid ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) (Obj.atom Y₉)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))
    (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂)
    (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈))
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_bt_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc10 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.atom Y₁))) (Word.whiskerR (wS₁Tgt (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))) (Obj.atom Y₉))
    (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₁₀)))).comp (Word.comp (pc20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc45 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc101 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL
    (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
    Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃)
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃))
    ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR ((Word.assoc (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)).comp ((Word.whiskerL
    (Obj.atom Y₇) (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉))).comp ((Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))).comp ((Word.whiskerR (Word.braid (Obj.atom Y₇) (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))).comp (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉)
    ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))
    (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂)
    (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈))
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 1: G4's atom in the generator's context. -/
theorem xL_tenEqC_al_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc10 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.atom Y₁))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))))
    (Obj.atom Y₉)) (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₁₀)))).comp (Word.comp (pc20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc45 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids) (h₂ : ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc10 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.atom Y₁))) (Word.whiskerR (wS₁Tgt (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))) (Obj.atom Y₉))
    (Obj.tensor (Obj.atom Y₈) (Obj.atom Y₁₀)))).comp (Word.comp (pc20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc45 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc101 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = y.braids) : rebrConj x y (ctxIso (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc10 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))) (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor
    (Obj.atom Y₆) (Obj.atom Y₁))) (trW (hexSVar₁W (Obj.atom Y₇) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))) (Obj.atom Y₉)) (Obj.tensor
    (Obj.atom Y₈) (Obj.atom Y₁₀)))) (Word.comp (pc20 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc45 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀)))) h₁ h₂ = rebrConj x y (ctxIso ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL
    (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
    Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃)
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃))
    ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (trW (hexSVar₁W
    (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))) ((((((((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid
    (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀)
    (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉)
    (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom
    Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom
    Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom
    Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))))) (h₁.trans (xL_tenEqC_bs_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqC_bt_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_tl_split₀, xLal_tl_split₁]
  exact rebrConj_ctx' _ ((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
      (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR
      (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
      Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
      (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
      Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
      Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
      (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
      Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom
      Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom
      Y₇)) (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor
      ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃))
      ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom
      Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom
      Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp
      ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂)
      ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor
      (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁)
      (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom
      Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom
      Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR
      (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂)))
      ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom
      Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp
      (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
      ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc
      (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp
      (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃)
      ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉)))
      ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
      (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor
      (Obj.atom Y₄)) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerR (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor
      (Obj.atom Y₁₀)))))))) ((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) ((Obj.atom
      Y₇).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom
      Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp
      ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
      ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom
      Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor
      ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
      ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom
      Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor
      ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
      Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor
      (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
      Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom
      Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom
      Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom
      Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
      Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁)
      (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
      (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (xL_tenEqC_hp_1 Y₁ Y₂
      Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqC_hq_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) _ _
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hu_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃))))).comp (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₁) (((Obj.atom Y₇).tensor
    (Obj.atom Y₉)).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃)))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₁)) (((Obj.atom Y₇).tensor
    (Obj.atom Y₉)).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))))).comp ((Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₁)))
    (Word.whiskerR (Word.braid (Obj.atom Y₇) (Obj.atom Y₉)) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))).comp ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₁)) (((Obj.atom Y₉).tensor (Obj.atom Y₇)).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃)))).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom
    Y₆) (Obj.atom Y₁) (((Obj.atom Y₉).tensor (Obj.atom Y₇)).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃)))).comp (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor (Obj.atom Y₃))))))))))).braids = ((((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL
    (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁) ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₂) (Obj.atom Y₃))).comp (Word.assocInv
    (Obj.atom Y₇) ((Obj.atom Y₉).tensor (Obj.atom Y₂)) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₂))) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂)))) (Obj.atom
    Y₃)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))))) (Obj.atom
    Y₃))).comp (Word.whiskerR ((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom
    Y₉) (Obj.atom Y₂))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) (Obj.atom Y₂)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉))) (Obj.atom Y₂)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉)))) (Obj.atom Y₂))) (Obj.atom Y₃))).comp ((Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₇) (Obj.atom Y₉))))) (Obj.atom Y₂)) (Obj.atom Y₃)).comp ((Word.whiskerR ((Word.assoc (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) (Obj.atom Y₂)))))))) (Obj.atom Y₃)).comp
    ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))))) (Obj.atom Y₃)).comp
    (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) (Obj.atom
    Y₃)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) (Obj.atom Y₃)).comp
    (Word.whiskerL (Obj.atom Y₁) ((Word.assoc (Obj.atom Y₉) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc
    (Obj.atom Y₇) (Obj.atom Y₂) (Obj.atom Y₃))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hL_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁)
    ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₂) (Obj.atom Y₃))).comp (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₉).tensor (Obj.atom
    Y₂)) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))) (Obj.atom Y₃)))).comp (Word.assocInv
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂)))) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))))) (Obj.atom Y₃))).comp (Word.whiskerR
    ((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) (Obj.atom Y₂))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) (Obj.atom Y₂)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))) (Obj.atom Y₂)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom
    Y₉)))) (Obj.atom Y₂))) (Obj.atom Y₃))).braids = [] := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hR_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.whiskerR ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₇))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) (Obj.atom Y₂)).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) (Obj.atom Y₂)))))))) (Obj.atom Y₃)).comp ((Word.assoc (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₆)
    ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₁) ((Word.assoc
    (Obj.atom Y₉) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) (Obj.atom
    Y₃))))))))))).braids = [] := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hsL_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))))))).strands = ((((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))))).tensor (Obj.atom Y₂)).tensor (Obj.atom Y₃)).strands := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hsR_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₇))))).tensor (Obj.atom Y₂)).tensor (Obj.atom Y₃)).strands = ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))))))).strands := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hv_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) ((Word.braid (Obj.atom Y₄) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))).comp (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))).braids = (((Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom
    Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄)))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hp_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).comp
    (Word.whiskerR (((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁) ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₉) (Obj.atom Y₂) (Obj.atom Y₃))).comp (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₉).tensor (Obj.atom Y₂)) (Obj.atom Y₃)))).comp (Word.assocInv
    (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂)))) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))))) (Obj.atom Y₃))).comp (Word.whiskerR ((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom
    Y₆) ((Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) (Obj.atom Y₂))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor
    (Obj.atom Y₉)) (Obj.atom Y₂)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉))) (Obj.atom Y₂)))).comp
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) (Obj.atom Y₂))) (Obj.atom Y₃))) ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))).comp (Word.assoc (((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))))).tensor (Obj.atom Y₂)) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))).comp (Word.assoc ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉))))) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).braids = (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
    Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃)
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃))
    ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) (Obj.atom Y₄) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_hq_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.assocInv ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₇))))) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))).comp ((Word.assocInv
    (((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))))).tensor (Obj.atom Y₂)) (Obj.atom Y₃) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))).comp ((Word.whiskerR ((Word.whiskerR ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₇))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇))
    (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) (Obj.atom Y₂)))))))) (Obj.atom Y₃)).comp ((Word.assoc (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₅)
    ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom
    Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₁) ((Word.assoc
    (Obj.atom Y₉) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) (Obj.atom
    Y₃))))))))))) ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))).comp (Word.comp (Word.comp (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc263 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).braids = (((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))
    (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂)
    (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈))
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_bs_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).comp
    ((icTgt (pc240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (Word.comp (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pc263 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL
    (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR
    (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    (Obj.atom Y₇) (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom
    Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) (Obj.atom Y₄) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (((Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.braid (Obj.atom Y₇) (Obj.atom Y₉))))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))).comp (Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))))) ((Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))).comp (((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉)
    (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (((((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv
    (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom
    Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom
    Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom
    Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqC_bt_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).comp
    ((icSrc (pc240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (Word.comp (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pc263 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL
    (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR
    (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    (Obj.atom Y₇) (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom
    Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) (Obj.atom Y₄) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (((Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))))) ((Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄)))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₇) (Obj.atom Y₉))))) ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))).comp (((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))) ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (((((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁)
    ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom
    Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))
    (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂)
    (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈))
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 2: G4's atom in the generator's context. -/
theorem xL_tenEqC_al_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).comp
    ((icTgt (pc240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (Word.comp (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pc263 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids) (h₂ : ((Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc251
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).comp ((icSrc (pc240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc241 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (Word.comp (Word.comp
    (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc263 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = y.braids) : rebrConj x y
    (ctxIso (Word.comp (pc188 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pc158 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc167 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pc151 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc125 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pc114 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pc215 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc251 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (Iso.symm (icW' (pc240 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc241
    Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) (Word.comp (Word.comp (pc254 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pc263 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pc101 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀))) h₁ h₂ = rebrConj x y (ctxIso (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom
    Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
    Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
    Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃)
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃))
    ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
    (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom
    Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) (Obj.atom Y₄) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₉))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))) ((icW' (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.braid (Obj.atom Y₇) (Obj.atom Y₉))))) ((Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))).symm
    (((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₇))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom
    Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom
    Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom
    Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor
    (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))))) (h₁.trans (xL_tenEqC_bs_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqC_bt_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_ctx_symm]
  rw [xLal_ctx_icW'_rebr_blocks (xL_tenEqC_hu_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) rfl]
  rw [xLal_ctx_icW'_conj (((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁) ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv
      (Obj.atom Y₉) (Obj.atom Y₂) (Obj.atom Y₃))).comp (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₉).tensor (Obj.atom Y₂)) (Obj.atom Y₃)))).comp (Word.assocInv
      (Obj.atom Y₁) ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor
      ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂)))) (Obj.atom Y₃)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
      Y₁).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₂))))) (Obj.atom Y₃))).comp (Word.whiskerR ((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL
      (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) (Obj.atom Y₂))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom
      Y₇).tensor (Obj.atom Y₉)) (Obj.atom Y₂)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉))) (Obj.atom
      Y₂)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) (Obj.atom Y₂))) (Obj.atom
      Y₃))) (Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.braid (Obj.atom Y₇)
      (Obj.atom Y₉))))) (Obj.atom Y₂)) (Obj.atom Y₃)) ((Word.whiskerR ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₇)))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor
      (Obj.atom Y₇))) (Obj.atom Y₂)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) (Obj.atom Y₂)).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) (Obj.atom Y₂)))))))) (Obj.atom Y₃)).comp ((Word.assoc (Obj.atom Y₅) ((Obj.atom
      Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₅)
      ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂)))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom
      Y₆) ((Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₂))) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₁) ((Word.assoc
      (Obj.atom Y₉) ((Obj.atom Y₇).tensor (Obj.atom Y₂)) (Obj.atom Y₃)).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) (Obj.atom
      Y₃))))))))))) ((Word.braid (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))).comp (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) (Obj.atom Y₄)))
      (xL_tenEqC_hL_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqC_hR_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqC_hsL_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      (xL_tenEqC_hsR_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  rw [xLal_ctx_icW'_shift]
  rw [xLal_ctx_icW'_shift]
  rw [xLal_ctx_icW'_rebr_blocks rfl (xL_tenEqC_hv_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  rw [rebrConj_symm, ctxIso_symm]
  exact rebrConj_ctx' _ (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
      (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
      ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR
      (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom
      Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
      (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
      Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
      Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
      (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
      Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom
      Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom
      Y₇)) (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor
      ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃))
      ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom
      Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom
      Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp
      ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂)
      ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor
      (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom
      Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.assocInv (Obj.atom Y₁)
      (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom
      Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom
      Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp ((((Word.whiskerR
      (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₂)))
      ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom
      Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp
      (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₇) ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor
      ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc
      (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))))).comp
      (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃)
      ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉)))
      ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom
      Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
      (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
      Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
      ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom
      Y₁) ((Obj.atom Y₇).tensor (Obj.atom Y₉)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom
      Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉))) ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
      ((Obj.atom Y₁).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₉)))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
      (Obj.atom Y₁₀)))))))) (((((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇)))) ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
      Y₆) ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₇))) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor
      (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇))
      ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₇) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
      Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₇)) ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₉) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
      ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid ((Obj.atom
      Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₇)) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
      Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor
      ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₈) (Obj.atom
      Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
      (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv
      (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃))
      ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))) (Obj.atom Y₄)))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)))
      (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₈)
      (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₉).tensor (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₁)
      (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₉)) (Obj.atom Y₈)) ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₁).tensor (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
      (Word.assoc (Obj.atom Y₁) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (xL_tenEqC_hp_2 Y₁ Y₂
      Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqC_hq_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) _ _

end

end TwoDualizableData

end Cattrace
