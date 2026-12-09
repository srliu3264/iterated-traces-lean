import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenPiE3_3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE3Assembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_AlignTools2

/-! # `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenEqE3Align4`: the alignment of G4's atoms 7–8 of `tenStrandBraidCompatE3` with the generator's factors

G2 TenEq hand, 2026-10-30, generator `lean/.sandbox/G2/G3handoff/xiL/teneq/gen_teneq.py` (a8b00's `gen_xl_align.py` method) for `XiCoreL_TenEqE3`. For each
factor k: `xL_tenEqE3_al_k : rebrConj x y (ctxIso preG ηG postG) h₁ h₂ = rebrConj x y (ctxIso preT ηT postT) …`, G4's atom in its own context (the segment
emitter's form, `XiCoreL_TenEqE3Assembly`) equals the generator's factor context (`xL_tenPiE3` at `X_i := Obj.atom Y_i`) between the same stations `x y`, by the
generic rewrites of `XiCoreL_AlignTools` (`xLal_tl_split₀…₄`: G4's one `tlW` of the prefix tensor against the generator's nested per-strand `tlW`s;
`xLal_ctx_icW'_rebr_blocks`/`_conj`/`_shift` for the interchanges) and `rebrConj_ctx'`. The braids facts are the named theorems `xL_tenEqE3_hp_k`,
`xL_tenEqE3_hq_k` (station bookkeeping), `xL_tenEqE3_bs_k`, `xL_tenEqE3_bt_k` (the whole source/target words), and for interchanges `xL_tenEqE3_hu_k`,
`xL_tenEqE3_hv_k`, `xL_tenEqE3_hL_k`, `xL_tenEqE3_hR_k`, `xL_tenEqE3_hsL_k`, `xL_tenEqE3_hsR_k`; all by `simp only`. -/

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
theorem xL_tenEqE3_hp_7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3379 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3380 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)))))).braids = (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₁) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hq_7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe3389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))).braids = (((((((((Word.whiskerR (Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom
    Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
    (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_bs_7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3379 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3380 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).comp
    ((Word.whiskerR (wR₁Tgt (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₅) (Obj.atom Y₆)) (Obj.atom Y₇)) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₂)
    (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))))))).comp (Word.comp (pe3389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₁) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerR ((Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇)).comp
    ((Word.whiskerR (Word.braid (Obj.atom Y₁) ((Obj.atom Y₅).tensor (Obj.atom Y₆))) (Obj.atom Y₇)).comp ((Word.assoc ((Obj.atom Y₅).tensor (Obj.atom Y₆))
    (Obj.atom Y₁) (Obj.atom Y₇)).comp ((Word.whiskerL ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Word.braid (Obj.atom Y₁) (Obj.atom Y₇))).comp (Word.assocInv
    ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇) (Obj.atom Y₁)))))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((((Word.whiskerR (Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))
    (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp
    (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆)
    (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉)
    (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀)
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom
    Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_bt_7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3379 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3380 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))).comp
    ((Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.tensor (Obj.tensor (Obj.atom Y₅) (Obj.atom Y₆)) (Obj.atom Y₇))) (Obj.tensor (Obj.atom Y₈) (Obj.tensor
    (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))))))).comp (Word.comp (pe3389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = ((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₁) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp ((Word.whiskerR (Word.braid (Obj.atom Y₁) (((Obj.atom Y₅).tensor (Obj.atom Y₆)).tensor (Obj.atom Y₇)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp
    (((((((((Word.whiskerR (Word.whiskerR (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom
    Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 7: G4's atom in the generator's context. -/
theorem xL_tenEqE3_al_7 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3379 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3380 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))).comp ((Word.whiskerR (wR₁Tgt (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₅) (Obj.atom Y₆)) (Obj.atom Y₇)) (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom
    Y₂) (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))))))).comp (Word.comp (pe3389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids) (h₂ : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3379 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3380 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀))))).comp ((Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.tensor (Obj.tensor (Obj.atom Y₅) (Obj.atom Y₆)) (Obj.atom Y₇))) (Obj.tensor (Obj.atom Y₈)
    (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄))))))).comp (Word.comp (pe3389 Y₁ Y₂
    Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids = y.braids) : rebrConj x y (ctxIso (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3379 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe3380 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))))) (trW (Iso.symm (hexRVar₁W (Obj.atom Y₁) (Obj.tensor (Obj.atom Y₅) (Obj.atom Y₆)) (Obj.atom Y₇)))
    (Obj.tensor (Obj.atom Y₈) (Obj.tensor (Obj.atom Y₂) (Obj.tensor (Obj.atom Y₉) (Obj.tensor (Obj.atom Y₁₀) (Obj.tensor (Obj.atom Y₃) (Obj.atom Y₄)))))))
    (Word.comp (pe3389 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3376 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))) h₁ h₂ = rebrConj x y (ctxIso (((((((((((Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL
    (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR
    (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom
    Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom
    Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom
    Y₁) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))) (trW ((hexRVar₁W (Obj.atom Y₁) ((Obj.atom Y₅).tensor (Obj.atom Y₆)) (Obj.atom Y₇))).symm ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))) (((((((((Word.whiskerR (Word.whiskerR
    (Word.assoc (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
    Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))) (h₁.trans (xL_tenEqE3_bs_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) ((xL_tenEqE3_bt_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  exact rebrConj_ctx' _ (((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
      (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
      Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
      (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom
      Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
      (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
      ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
      Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom
      Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom
      Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
      ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
      ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom
      Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄))))))).comp (((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))
      (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
      (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
      ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc
      (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor
      (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp ((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆)
      (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom
      Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))) (((((((((Word.whiskerR (Word.whiskerR (Word.assoc
      (Obj.atom Y₅) (Obj.atom Y₆) (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
      ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom
      Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR
      (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor
      ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom
      Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp
      (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
      (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid
      (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
      (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor
      (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp (((Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
      ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc
      (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))
      (xL_tenEqE3_hp_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE3_hq_7 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) _ _
omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hu_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) (((Obj.atom Y₁).tensor (Obj.atom Y₈)).tensor
    (Obj.atom Y₉))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (((Obj.atom Y₁).tensor (Obj.atom Y₈)).tensor (Obj.atom Y₉)))).comp
    ((Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) (Word.whiskerR (Word.braid (Obj.atom Y₁) (Obj.atom Y₈)) (Obj.atom Y₉))).comp
    ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (((Obj.atom Y₈).tensor (Obj.atom Y₁)).tensor (Obj.atom Y₉))).comp (Word.whiskerL (Obj.atom
    Y₅) ((Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (((Obj.atom Y₈).tensor (Obj.atom Y₁)).tensor (Obj.atom Y₉))).comp (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) (Obj.atom Y₉)))))))))).braids = (((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆)
    ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) (Obj.atom Y₉))).comp (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom
    Y₈)) (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) (Obj.atom Y₉)))).comp (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) (Obj.atom Y₉))).comp ((Word.whiskerR (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.braid (Obj.atom Y₁) (Obj.atom Y₈))))) (Obj.atom Y₉)).comp ((Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₅)
    ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁))) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc
    (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) (Obj.atom
    Y₉)))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hL_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₇)
    (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) (Obj.atom Y₉))).comp (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) (Obj.atom Y₉)))).comp
    (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) (Obj.atom Y₉))).braids = [] := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hR_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁)))) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))
    (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) (Obj.atom Y₉)).comp (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) (Obj.atom Y₉)))))))).braids = [] := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hsL_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₉)))))).strands = (((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom
    Y₈))))).tensor (Obj.atom Y₉)).strands := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hsR_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁))))).tensor (Obj.atom Y₉)).strands = ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom
    Y₁).tensor (Obj.atom Y₉)))))).strands := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hv_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (Word.whiskerL (Obj.atom Y₉) ((Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))).comp ((Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))).comp (Word.assoc (Obj.atom Y₁₀)
    (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).braids = ((((Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))).comp (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hp_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp (Word.whiskerR ((Word.whiskerL (Obj.atom Y₅)
    ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) (Obj.atom Y₉))).comp (Word.assocInv (Obj.atom Y₇)
    ((Obj.atom Y₁).tensor (Obj.atom Y₈)) (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))
    (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) (Obj.atom Y₉)))
    ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.assoc ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))))) (Obj.atom Y₉) ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).braids = (((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
    (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.braid
    (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((((Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
    Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_hq_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : (((Word.assocInv ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₁))))) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))).comp ((Word.whiskerR
    ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom
    Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁))) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc
    (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) (Obj.atom
    Y₉)))))))) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))).comp (pe3435 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))).braids =
    ((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₁))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom
    Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_bs_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((icSrc (pe3413 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe3415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (pe3435 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids = ((((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom
    Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃)
    ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor
    (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.braid
    (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((((Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
    Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))))) (((Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom
    Y₃).tensor (Obj.atom Y₄)))).comp (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.braid (Obj.atom Y₁) (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp ((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁))) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁)
    ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
set_option linter.unusedSimpArgs false in
theorem xL_tenEqE3_bt_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((icTgt (pe3413 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
    (pe3415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (pe3435 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids = ((((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom
    Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃)
    (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃)
    ((Obj.atom Y₄).tensor ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerR (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅)
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor
    (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
    Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom
    Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor
    (Obj.atom Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc
    (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
    (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.braid
    (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((((Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
    Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.braid (Obj.atom Y₁) (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁))))) (((Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))).comp (Word.whiskerL
    (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc
    (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp ((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁))) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc
    (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom
    Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append, List.singleton_append]

/-- Factor 8: G4's atom in the generator's context. -/
theorem xL_tenEqE3_al_8 (Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀ : B) {x y : Word ((Obj.atom Y₁).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor ((Obj.atom Y₄).tensor
    ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))) ((Obj.atom Y₅).tensor
    ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₁).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))} (h₁ : x.braids = ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇
    Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈
    Y₉ Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp ((icSrc (pe3413 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (pe3415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (pe3435 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids) (h₂ : ((Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉
    Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))).comp
    ((icTgt (pe3413 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)).comp (pe3435 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀))).braids = y.braids) :
    rebrConj x y (ctxIso (Word.comp (pe3154 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3129 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (pe3320 Y₁ Y₂ Y₃ Y₄ Y₅
    Y₆ Y₇ Y₈ Y₉ Y₁₀) (Word.comp (Word.comp (pe3397 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3403 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (Word.comp (pe3374 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆
    Y₇ Y₈ Y₉ Y₁₀) (pe3424 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)))))) (icW' (pe3413 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (pe3415 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) (pe3435 Y₁
    Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) h₁ h₂ = rebrConj x y (ctxIso (((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
    (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom
    Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom
    Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
    Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
    (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
    Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom Y₄)
    ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL
    (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor (Obj.atom
    Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
    (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))))).comp
    (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom
    Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
    (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assocInv
    (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor
    ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (((((((Word.whiskerL
    (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))) (Obj.atom Y₂)) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc
    (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈)
    (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom
    Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) (Obj.atom Y₇) ((Obj.atom Y₈).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁)
    (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇))) ((Obj.atom
    Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerR (Word.braid
    (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((((Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR
    (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor
    ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁)))
    ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
    (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
    Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom
    Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp
    (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈)
    (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
    (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂)
    (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor
    ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv
    (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
    (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom
    Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
    Y₄)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
    ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))) (icW' (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
    (Word.whiskerL (Obj.atom Y₇) (Word.braid (Obj.atom Y₁) (Obj.atom Y₈))))) (((Word.whiskerL (Obj.atom Y₉) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀)
    ((Obj.atom Y₃).tensor (Obj.atom Y₄)))).comp (Word.whiskerL (Obj.atom Y₉) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor
    (Obj.atom Y₄))))).comp (Word.whiskerL (Obj.atom Y₉) (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂) ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))) ((((Word.assoc
    (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
    (Obj.atom Y₁))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom
    Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
    Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
    (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))
    (h₁.trans (xL_tenEqE3_bs_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)) ((xL_tenEqE3_bt_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀).symm.trans h₂) := by
  rw [xLal_ctx_icW'_rebr_blocks (xL_tenEqE3_hu_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) rfl]
  rw [xLal_ctx_icW'_conj ((Word.whiskerL (Obj.atom Y₅) ((Word.whiskerL (Obj.atom Y₆) ((Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈)
      (Obj.atom Y₉))).comp (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₆) ((Obj.atom
      Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈))) (Obj.atom Y₉)))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom
      Y₁).tensor (Obj.atom Y₈)))) (Obj.atom Y₉))) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.braid (Obj.atom Y₁) (Obj.atom Y₈))))) (Obj.atom Y₉)) ((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor
      (Obj.atom Y₁)))) (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₅) ((Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))
      (Obj.atom Y₉)).comp (Word.whiskerL (Obj.atom Y₆) ((Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁)) (Obj.atom Y₉)).comp (Word.whiskerL
      (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) (Obj.atom Y₉)))))))) ((Word.assocInv (Obj.atom Y₂) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom
      Y₄))).comp ((Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₁₀)) ((Obj.atom Y₃).tensor (Obj.atom Y₄))).comp (Word.assoc (Obj.atom Y₁₀) (Obj.atom Y₂)
      ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) (xL_tenEqE3_hL_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE3_hR_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      (xL_tenEqE3_hsL_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE3_hsR_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  rw [xLal_ctx_icW'_shift]
  rw [xLal_ctx_icW'_rebr_blocks rfl (xL_tenEqE3_hv_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)]
  exact rebrConj_ctx' _ (((((((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.whiskerL (Obj.atom Y₅)
      (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₃) (Word.whiskerL (Obj.atom Y₄) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
      Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL
      (Obj.atom Y₃) (Word.assocInv (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₃) ((Obj.atom Y₄).tensor ((Obj.atom
      Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor
      (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.braid
      ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))).comp ((((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom
      Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerR (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom
      Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom
      Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))) ((Obj.atom
      Y₉).tensor (Obj.atom Y₁₀))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀)))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom
      Y₈) ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₃) (Obj.atom
      Y₄) ((Obj.atom Y₉).tensor (Obj.atom Y₁₀))))))))))).comp (((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₃) (Obj.atom Y₄) ((Obj.atom Y₉).tensor
      (Obj.atom Y₁₀))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.braid ((Obj.atom Y₃).tensor (Obj.atom Y₄)) ((Obj.atom Y₉).tensor (Obj.atom
      Y₁₀)))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL
      (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₁₀) ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((((Word.whiskerL
      (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assocInv (Obj.atom Y₇) (Obj.atom Y₈) ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂)
      (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₂) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor
      ((Obj.atom Y₇).tensor (Obj.atom Y₈))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL
      (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₂) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor
      ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.braid (Obj.atom Y₂) ((Obj.atom
      Y₅).tensor ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈))))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄))))))).comp (((((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₈)))
      (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR
      (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₈)) (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
      ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.assoc (Obj.atom Y₇) (Obj.atom Y₈) (Obj.atom Y₂)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂)))) ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assoc
      (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₂))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor
      (Obj.atom Y₂)) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₂) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp (((((Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆)
      (Obj.atom Y₇) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp
      (Word.whiskerL (Obj.atom Y₁) (Word.assocInv (Obj.atom Y₅) ((Obj.atom Y₆).tensor (Obj.atom Y₇)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.assocInv (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom
      Y₆).tensor (Obj.atom Y₇))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))).comp (Word.whiskerR (Word.braid (Obj.atom Y₁) ((Obj.atom Y₅).tensor ((Obj.atom Y₆).tensor (Obj.atom Y₇)))) ((Obj.atom Y₈).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (((((Word.whiskerR (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor (Obj.atom Y₇)) (Obj.atom Y₁)) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄))))))).comp (Word.whiskerR (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) (Obj.atom Y₇) (Obj.atom Y₁))) ((Obj.atom
      Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assoc (Obj.atom Y₅)
      ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor (Obj.atom Y₁))) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor
      ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom Y₆) ((Obj.atom Y₇).tensor (Obj.atom Y₁)) ((Obj.atom
      Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom
      Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) (Obj.atom Y₁) ((Obj.atom Y₈).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₉).tensor ((Obj.atom
      Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))))).comp (((Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇)
      (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL (Obj.atom Y₈) (Word.assocInv (Obj.atom Y₂) (Obj.atom Y₉) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
      (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁)
      (Word.whiskerL (Obj.atom Y₈) (Word.whiskerR (Word.braid (Obj.atom Y₂) (Obj.atom Y₉)) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom
      Y₄)))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.whiskerL (Obj.atom Y₁) (Word.whiskerL
      (Obj.atom Y₈) (Word.assoc (Obj.atom Y₉) (Obj.atom Y₂) ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))))).comp ((((Word.whiskerL
      (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₈) ((Obj.atom Y₉).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆)
      (Word.assocInv (Obj.atom Y₇) ((Obj.atom Y₁).tensor (Obj.atom Y₈)) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor
      (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assocInv (Obj.atom Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))
      ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))).comp (Word.assocInv (Obj.atom Y₅) ((Obj.atom
      Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₁).tensor (Obj.atom Y₈)))) ((Obj.atom Y₉).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₃).tensor (Obj.atom Y₄)))))))) ((((Word.assoc (Obj.atom Y₅) ((Obj.atom Y₆).tensor ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁)))) ((Obj.atom
      Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.assoc (Obj.atom
      Y₆) ((Obj.atom Y₇).tensor ((Obj.atom Y₈).tensor (Obj.atom Y₁))) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor
      (Obj.atom Y₄)))))))).comp (Word.whiskerL (Obj.atom Y₅) (Word.whiskerL (Obj.atom Y₆) (Word.assoc (Obj.atom Y₇) ((Obj.atom Y₈).tensor (Obj.atom Y₁))
      ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄))))))))).comp (Word.whiskerL (Obj.atom Y₅)
      (Word.whiskerL (Obj.atom Y₆) (Word.whiskerL (Obj.atom Y₇) (Word.assoc (Obj.atom Y₈) (Obj.atom Y₁) ((Obj.atom Y₉).tensor ((Obj.atom Y₁₀).tensor ((Obj.atom
      Y₂).tensor ((Obj.atom Y₃).tensor (Obj.atom Y₄)))))))))) (xL_tenEqE3_hp_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀) (xL_tenEqE3_hq_8 Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ Y₉ Y₁₀)
      _ _

end

end TwoDualizableData

end Cattrace
