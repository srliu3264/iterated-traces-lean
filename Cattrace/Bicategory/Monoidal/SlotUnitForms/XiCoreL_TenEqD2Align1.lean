import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiD2_2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2Assembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiTlSplitTools

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqD2Align1`: the alignment of G4's atoms 1–2 of `tenStrandBraidCompatD2` with the generator's factors

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (a8b00's `gen_xl_align.py` method) for `XiCoreL_TenEqD2`. For each
factor k: `xL_tenEqD2_al_k : rebrConj x y (ctxIso preG ηG postG) h₁ h₂ = rebrConj x y (ctxIso preT ηT postT) …`, G4's atom in its own context (the segment
emitter's form, `XiCoreL_TenEqD2Assembly`) equals the generator's factor context (`xL_tenPiD2` at `X_i := Obj.atom Y_i`) between the same stations `x y`, by the
generic rewrites of `XiCoreL_AlignTools` (`xLal_tl_split₀…₄`: G4's one `tlW` of the prefix tensor against the generator's nested per-strand `tlW`s;
`xLal_ctx_icW'_rebr_blocks`/`_conj`/`_shift` for the interchanges) and `rebrConj_ctx'`. The braids facts are the named theorems `xL_tenEqD2_hp_k`,
`xL_tenEqD2_hq_k` (station bookkeeping), `xL_tenEqD2_bs_k`, `xL_tenEqD2_bt_k` (the whole source/target words), and for interchanges `xL_tenEqD2_hu_k`,
`xL_tenEqD2_hv_k`, `xL_tenEqD2_hL_k`, `xL_tenEqD2_hR_k`, `xL_tenEqD2_hsL_k`, `xL_tenEqD2_hsR_k`; all by `simp only`. -/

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
theorem xL_tenEqD2_hp_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₇))) ((((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₈)).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₇)) ((((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₈)).tensor
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₇)
    ((((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₈)).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).braids =
    ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆)
    (Obj.atom Y₇) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid (Obj.atom Y₃) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom
    Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₃))) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor
    ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom
    Y₇) (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₈) (Obj.atom Y₉) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerR (Word.braid (Obj.atom Y₈) (Obj.atom Y₉)) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assoc
    (Obj.atom Y₉) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅)
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₂).tensor ((Obj.atom Y₅).tensor
    (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerR (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerR (Word.braid ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom
    Y₅).tensor (Obj.atom Y₆))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))).comp ((((Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₁).tensor (Obj.atom Y₂))) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₂)) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) ((Obj.atom Y₇).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂)
    (Obj.atom Y₇) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₇)) ((Obj.atom Y₃).tensor ((Obj.atom
    Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₁) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀))))))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₉) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom
    Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₉)))
    ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₉))) ((Obj.atom Y₈).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₉)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₈).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
    Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom
    Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₄) (Obj.atom
    Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₈) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₈)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₈)))
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₈)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_hq_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₇) (((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃)))).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₇)) (((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₃)))).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))).comp ((Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₇))) (((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃)))).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))).comp
    (Word.comp (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).braids =
    (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor
    (Obj.atom Y₃)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₄).tensor
    (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom
    Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
    Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp
    (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃))
    (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁)
    ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_bs_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.atom Y₇)))) (Word.whiskerR (wS₁Tgt (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃)) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₄) (Obj.atom
    Y₁₀)))).comp (Word.comp (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))).braids = (((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid
    (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₄))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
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
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₈) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₈))
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃))
    (Obj.atom Y₈)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR ((Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₈)).comp ((Word.whiskerL (Obj.atom
    Y₉) (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₈))).comp ((Word.assocInv (Obj.atom Y₉) (Obj.atom Y₈) ((Obj.atom Y₂).tensor (Obj.atom
    Y₃))).comp ((Word.whiskerR (Word.braid (Obj.atom Y₉) (Obj.atom Y₈)) ((Obj.atom Y₂).tensor (Obj.atom Y₃))).comp (Word.assoc (Obj.atom Y₈) (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor (Obj.atom Y₃))))))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) ((Obj.atom
    Y₄).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃)
    (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_bt_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.atom Y₇)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₄)
    (Obj.atom Y₁₀)))).comp (Word.comp (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))))).braids = (((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid
    (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₄))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₄))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₄) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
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
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₈) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₈))
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃))
    (Obj.atom Y₈)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₈)) ((Obj.atom Y₄).tensor
    (Obj.atom Y₁₀))))))).comp (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃)
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄)
    (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇)
    (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp
    (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃))
    (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁)
    ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 1: G4's atom in the generator's context. -/
theorem xL_tenEqD2_al_1 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.atom Y₇)))) (Word.whiskerR (wS₁Tgt (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃)) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₄) (Obj.atom
    Y₁₀)))).comp (Word.comp (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))).braids) (h₂ : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (Word.whiskerR (Word.braid
    (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₈)) (Obj.tensor (Obj.atom Y₄) (Obj.atom Y₁₀)))).comp (Word.comp (pd2274 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = y.braids) : rebrConj x y
    (ctxIso (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2138 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2259 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))))
    (tlW (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (trW (Iso.symm (hexSVar₁W (Obj.atom Y₉) (Obj.tensor
    (Obj.atom Y₂) (Obj.atom Y₃)) (Obj.atom Y₈))) (Obj.tensor (Obj.atom Y₄) (Obj.atom Y₁₀)))) (Word.comp (pd2274 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) h₁ h₂ = rebrConj x y (ctxIso ((((((((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom
    Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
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
    Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₈) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₈))
    ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃))
    (Obj.atom Y₈)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (tlW (Obj.atom Y₇) (trW ((hexSVar₁W
    (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₈))).symm ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))) (((((((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor
    (Obj.atom Y₃))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom
    Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom
    Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor
    (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
    Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid
    (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (h₁.trans (xL_tenEqD2_bs_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))
    ((xL_tenEqD2_bt_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_tl_split₀, xLal_tl_split₁, xLal_tl_split₂]
  exact rebrConj_ctx' _ ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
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
      (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
      Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
      (Word.whiskerR (Word.braid (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
      (Word.assoc (Obj.atom Y₈) (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₈) ((Obj.atom
      Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₈)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉)
      ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom
      Y₃) (Obj.atom Y₈))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
      Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₈)) ((Obj.atom Y₄).tensor
      (Obj.atom Y₁₀))))))))) (((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
      (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom
      Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom
      Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
      (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom
      Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
      Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom
      Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
      Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR
      (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom
      Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom
      Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈)
      ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))))))))))) (xL_tenEqD2_hp_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_hq_1 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) _ _
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_hp_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₇))) (((((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor
    (Obj.atom Y₃))).tensor (Obj.atom Y₄)).tensor (Obj.atom Y₈)).tensor (Obj.atom Y₁₀)))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₁).tensor (Obj.atom Y₇)) (((((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₄)).tensor (Obj.atom Y₈)).tensor (Obj.atom
    Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₇) (((((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₄)).tensor (Obj.atom Y₈)).tensor (Obj.atom Y₁₀))))))).braids = (((((((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom
    Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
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
    Y₁₀)))))))))))).comp (((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₈))) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₈)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)))) (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom
    Y₃) (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)) (Obj.atom Y₈))
    (Obj.atom Y₁₀)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_hq_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₇) (((Obj.atom Y₈).tensor (((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₄))).tensor (Obj.atom Y₁₀))))).comp
    ((Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₁).tensor (Obj.atom Y₇)) (((Obj.atom Y₈).tensor (((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₄))).tensor (Obj.atom Y₁₀)))).comp ((Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₁).tensor
    (Obj.atom Y₇))) (((Obj.atom Y₈).tensor (((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₄))).tensor (Obj.atom Y₁₀))).comp
    (Word.comp (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).braids =
    ((((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))) (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃)
    (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_bs_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (Word.whiskerR (wS₁Tgt
    (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀))).comp (Word.comp (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = ((((((((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom
    Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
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
    Y₁₀)))))))))))).comp (((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₈))) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₈)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)))) (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom
    Y₃) (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)) (Obj.atom Y₈))
    (Obj.atom Y₁₀)))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR ((Word.assoc ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄) (Obj.atom Y₈)).comp ((Word.whiskerL ((Obj.atom
    Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Word.braid (Obj.atom Y₄) (Obj.atom Y₈))).comp ((Word.assocInv ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor
    (Obj.atom Y₃))) (Obj.atom Y₈) (Obj.atom Y₄)).comp ((Word.whiskerR (Word.braid ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₈))
    (Obj.atom Y₄)).comp (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄)))))) (Obj.atom Y₁₀)))))).comp
    ((((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))) (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃)
    (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqD2_bt_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (Word.whiskerR (Word.braid
    (Obj.tensor (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄)) (Obj.atom Y₈)) (Obj.atom Y₁₀))).comp (Word.comp (pd2306 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids = ((((((((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom
    Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄)
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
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
    Y₁₀)))))))))))).comp (((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₈))) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₈)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)))) (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom
    Y₃) (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)) (Obj.atom Y₈))
    (Obj.atom Y₁₀)))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR (Word.braid (((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor (Obj.atom Y₃))).tensor (Obj.atom Y₄)) (Obj.atom Y₈)) (Obj.atom Y₁₀)))))).comp
    ((((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL
    (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))) (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom
    Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃)
    (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁)
    (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 2: G4's atom in the generator's context. -/
theorem xL_tenEqD2_al_2 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄
    Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (Word.whiskerR (wS₁Tgt
    (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄) (Obj.atom Y₈)) (Obj.atom Y₁₀))).comp (Word.comp (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).braids) (h₂ : ((Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))).comp ((Word.whiskerL (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁)
    (Obj.atom Y₇)))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄)) (Obj.atom Y₈))
    (Obj.atom Y₁₀))).comp (Word.comp (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀))))).braids = y.braids) : rebrConj x y (ctxIso (Word.comp (pd2249 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pd2219 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (pd2228 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pd2212 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2186 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (Word.comp (pd2175 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pd2162 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2290 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))))) (tlW
    (Obj.tensor (Obj.atom Y₅) (Obj.tensor (Obj.atom Y₆) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₇)))) (trW (Iso.symm (hexSVar₁W (Obj.tensor (Obj.atom Y₉)
    (Obj.tensor (Obj.atom Y₂) (Obj.atom Y₃))) (Obj.atom Y₄) (Obj.atom Y₈))) (Obj.atom Y₁₀))) (Word.comp (pd2306 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp
    (pd266 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pd2112 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))) h₁ h₂ = rebrConj x y (ctxIso (((((((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom
    Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.braid (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom
    Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₄)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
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
    Y₁₀)))))))))))).comp (((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor (Obj.atom Y₈)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₈))) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    (Obj.atom Y₈)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)))) (Obj.atom
    Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom
    Y₃) (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)) (Obj.atom Y₈))
    (Obj.atom Y₁₀)))))))) (tlW (Obj.atom Y₅) (tlW (Obj.atom Y₆) (tlW (Obj.atom Y₁) (tlW (Obj.atom Y₇) (trW ((hexSVar₁W ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor (Obj.atom Y₃))) (Obj.atom Y₄) (Obj.atom Y₈))).symm (Obj.atom Y₁₀)))))) ((((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor
    (Obj.atom Y₃)) (Obj.atom Y₄))) (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom
    Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉)
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom
    Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom
    Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom
    Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom
    Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR
    (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (h₁.trans (xL_tenEqD2_bs_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) ((xL_tenEqD2_bt_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_tl_split₀, xLal_tl_split₁, xLal_tl_split₂]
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
      (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₈).tensor (Obj.atom Y₁₀)))))))))))).comp (((((((((Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) (Obj.atom Y₈) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
      Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃)
      ((Obj.atom Y₄).tensor (Obj.atom Y₈)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₈)))
      (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇)
      (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor (Obj.atom Y₈)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₈)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv
      (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₈))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
      (Obj.atom Y₄))) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerR (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))
      (Obj.atom Y₈)) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₇) (Word.whiskerR (Word.whiskerR (Word.assocInv (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)) (Obj.atom Y₈)) (Obj.atom Y₁₀))))))))
      ((((((((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL
      (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄))) (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL
      (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
      (Obj.atom Y₄)))) (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) (Obj.atom Y₁₀)))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈)
      (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) (Obj.atom Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom
      Y₆) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₃) (Word.braid (Obj.atom Y₄) (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor
      (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₇)) ((Obj.atom
      Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor ((Obj.atom Y₁₀).tensor (Obj.atom Y₄))))))))))).comp (((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) (Obj.atom
      Y₁₀) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
      (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₃) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
      (Word.whiskerR (Word.braid ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₁₀)) (Obj.atom Y₄))))))))).comp ((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom
      Y₁₀) ((Obj.atom Y₂).tensor (Obj.atom Y₃)) (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerL (Obj.atom Y₁₀) (Word.assoc (Obj.atom Y₂) (Obj.atom
      Y₃) (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁)
      (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))))))))))) (xL_tenEqD2_hp_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqD2_hq_2 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) _ _

end

end TwoDualizableData

end Cattrace
